## Phase 2: resolve unversioned names through TypeCache, validate each AST node,
## then lower it to TlaNode. Unsupported nodes always become source-located
## diagnostics instead of being silently copied or skipped.
import std/[strutils, tables]
import plugins
import nifcore
import ./[collect, errors, global, proofmodel, types]

type
  Substitution = tuple[formal: SymId, actual: NifCursor]
  Lowering = object
    proof: RawProof
    cache: TypeCache
    nextGenerated: int
    callStack: seq[SymId]
    intermediate: seq[TlaDefinition]

proc symbol(name: NifCursor): TlaNode = symbolNode(nifcore.symId(name))

proc operation(name: string; operands: varargs[TlaNode]): TlaNode =
  result = node(tnOperator)
  result.op = name
  for operand in operands: result.children.add operand

proc lowerError(n: NifCursor; message: string) = reportNodeError(n, message)

proc replaced(substitutions: seq[Substitution]; id: SymId): NifCursor =
  for substitution in substitutions:
    if substitution.formal == id: return substitution.actual
  default(NifCursor)

proc resolveRoutine(lowering: var Lowering; name: string;
                    argumentTypes: openArray[string]; at: NifCursor): NifCursor =
  ## Pragma identifiers are unversioned source names. TypeCache selects the
  ## overload first, then the global SymId table supplies stable proof identity.
  result = default(NifCursor)
  let typeId = lowering.cache.resolveProcOverload(name, argumentTypes)
  if typeId < 0 or typeId >= lowering.cache.instances.len:
    lowerError(at, "cannot resolve `" & name & "` for argument types [" &
      argumentTypes.join(", ") & "]")
    return default(NifCursor)
  let symbolName = lowering.cache.instances[typeId].name
  let id = getSymId(symbolName)
  if not hasDecl(id):
    lowerError(at, "resolved declaration for `" & name & "` is missing from the module symbol table")
    return default(NifCursor)
  lowering.proof.overloadToSym[name & "(" & argumentTypes.join(",") & ")"] = id
  lowering.proof.shortToSym[name] = id
  if id notin lowering.proof.usedFunctions: lowering.proof.usedFunctions.add id
  lowering.proof.symbolNames[id] = symbolName
  lowering.proof.symbolTypes[id] = lowering.cache.instances[typeId].returnType
  getDecl(id)

proc expressionType(lowering: var Lowering; expression: NifCursor;
                    substitutions: seq[Substitution]): string
proc lowerExpression(lowering: var Lowering; expression: NifCursor;
                     substitutions: seq[Substitution]): TlaNode

proc expressionType(lowering: var Lowering; expression: NifCursor;
                    substitutions: seq[Substitution]): string =
  result = ""
  if expression.kind == Ident:
    let id = lowering.proof.shortToSym.getOrDefault(expression.identText)
    return lowering.proof.symbolTypes.getOrDefault(id, "")
  if expression.kind in {Symbol, SymbolDef}:
    let actual = replaced(substitutions, nifcore.symId(expression))
    if actual.hasMore and (actual.kind != Symbol or nifcore.symId(actual) != nifcore.symId(expression)):
      return expressionType(lowering, actual, substitutions)
    return lowering.proof.symbolTypes.getOrDefault(nifcore.symId(expression), "")
  if expression.kind == IntLit: return "int"
  if expression.kind != TagLit: return ""
  case expression.exprKind
  of TrueX, FalseX, EqX, NeqX, LeX, LtX, AndX, OrX, NotX:
    return "bool"
  of AddX, SubX, MulX, DivX:
    return expressionType(lowering, asBinaryOp(expression).operand1, substitutions)
  of InfixX:
    let parts = childrenSeq(expression)
    if parts.len >= 3:
      let operatorName = shortName(parts[0])
      if operatorName in ["=", "==", "!=", "<>", "<", "<=", ">", ">=", "and", "or"]:
        return "bool"
      return expressionType(lowering, parts[1], substitutions)
  of CallX:
    let parts = childrenSeq(expression)
    if parts.len >= 1:
      var argumentTypes: seq[string] = @[]
      for i in 1 ..< parts.len:
        argumentTypes.add expressionType(lowering, parts[i], substitutions)
      let typeId = lowering.cache.resolveProcOverload(shortName(parts[0]), argumentTypes)
      if typeId >= 0 and typeId < lowering.cache.instances.len:
        return lowering.cache.instances[typeId].returnType
  else:
    discard
  ""

proc lowerHelperCall(lowering: var Lowering; call: NifCursor;
                     substitutions: seq[Substitution]): TlaNode =
  result = node(tnInvalid)
  let parts = childrenSeq(call)
  if parts.len == 0:
    lowerError(call, "empty function call cannot be lowered")
    return
  let name = shortName(parts[0])
  var argumentTypes: seq[string] = @[]
  for i in 1 ..< parts.len:
    argumentTypes.add expressionType(lowering, parts[i], substitutions)
  let routineNode = resolveRoutine(lowering, name, argumentTypes, call)
  if not routineNode.hasMore: return
  let routine = asRoutine(routineNode)
  let routineId = nifcore.symId(routine.name)
  if routineNode.stmtKind == ProcS:
    lowerError(call, "procedure `" & name & "` cannot be used as a value expression")
    return
  if routineId in lowering.callStack:
    lowerError(call, "recursive helper function `" & name & "` is unsupported")
    return
  var functionSubstitutions = substitutions
  var argIndex = 1
  for parameter in routine.params.children:
    if argIndex >= parts.len:
      lowerError(call, "function `" & name & "` received too few arguments")
      return
    functionSubstitutions.add (nifcore.symId(asLocal(parameter).name), parts[argIndex])
    inc argIndex
  if argIndex != parts.len:
    lowerError(call, "function `" & name & "` received too many arguments")
    return

  var returnExpr = default(NifCursor)
  for statement in routine.body.children:
    case statement.stmtKind
    of AsgnS:
      let assignment = childrenSeq(statement)
      if assignment.len == 2 and shortName(assignment[0]) == "result":
        returnExpr = assignment[1]
      else:
        lowerError(statement, "helper functions may only assign to `result` before returning")
      break
    of RetS:
      returnExpr = firstChild(statement)
      break
    of ResultS:
      continue
    else:
      lowerError(statement, "helper function contains an unsupported statement before its return")
      break
  if not returnExpr.hasMore:
    lowerError(routineNode, "helper function `" & name & "` has no value return")
    return

  ## tlanif definitions have no source-level parameter list, so specialize a
  ## helper at its call site by substituting the actual expressions first.
  let generatedName = name & "_" & lowering.proof.name & "_" & $lowering.nextGenerated
  inc lowering.nextGenerated
  lowering.callStack.add routineId
  let body = lowerExpression(lowering, returnExpr, functionSubstitutions)
  lowering.callStack.setLen(lowering.callStack.len - 1)
  let generatedId = genSym()
  lowering.intermediate.add TlaDefinition(name: generatedName, id: generatedId, body: body)
  result = symbolNode(generatedId)

proc lowerExpression(lowering: var Lowering; expression: NifCursor;
                     substitutions: seq[Substitution]): TlaNode =
  result = node(tnInvalid)
  if expression.kind == Ident:
    let id = lowering.proof.shortToSym.getOrDefault(expression.identText)
    if id == SymId(0):
      lowerError(expression, "untyped identifier `" & expression.identText &
        "` does not name a tlaInit proof variable")
      return
    return symbolNode(id)
  if expression.kind in {Symbol, SymbolDef}:
    let id = nifcore.symId(expression)
    let actual = replaced(substitutions, id)
    if actual.hasMore and (actual.kind != Symbol or nifcore.symId(actual) != id):
      return lowerExpression(lowering, actual, substitutions)
    return symbol(expression)
  if expression.kind == IntLit:
    result = node(tnInteger)
    result.integer = expression.intValue
    return
  if expression.kind != TagLit:
    lowerError(expression, "expected a typed expression, found an unsupported NIF token")
    return

  case expression.exprKind
  of TrueX, FalseX:
    result = node(tnBoolean)
    result.boolean = expression.exprKind == TrueX
  of InfixX:
    let parts = childrenSeq(expression)
    if parts.len < 3:
      lowerError(expression, "infix expression is missing an operand")
      return
    let operatorName = shortName(parts[0])
    let operatorTag = case operatorName
      of "and": "and"
      of "or": "or"
      of "=", "==": "eq"
      of "!=", "<>": "neq"
      of "<": "lt"
      of "<=": "le"
      of ">": "gt"
      of ">=": "ge"
      of "+": "plus"
      of "-": "minus"
      of "*": "mul"
      of "div": "div"
      of "mod": ""
      else: ""
    if operatorTag.len == 0:
      lowerError(parts[0], "operator `" & operatorName & "` is not supported by tlanif")
      return
    result = operation(operatorTag,
      lowerExpression(lowering, parts[1], substitutions),
      lowerExpression(lowering, parts[2], substitutions))
  of AddX, SubX, MulX, DivX, EqX, NeqX, LeX, LtX:
    let operationNode = asBinaryOp(expression)
    let operatorTag = case expression.exprKind
      of AddX: "plus"
      of SubX: "minus"
      of MulX: "mul"
      of DivX: "div"
      of EqX: "eq"
      of NeqX: "neq"
      of LeX: "le"
      of LtX: "lt"
      else: ""
    result = operation(operatorTag,
      lowerExpression(lowering, operationNode.operand1, substitutions),
      lowerExpression(lowering, operationNode.operand2, substitutions))
  of AndX, OrX:
    result = node(if expression.exprKind == AndX: tnAnd else: tnOr)
    for child in expression.children: result.children.add lowerExpression(lowering, child, substitutions)
  of NotX:
    result = operation("not", lowerExpression(lowering, firstChild(expression), substitutions))
  of ExprX:
    result = lowerExpression(lowering, firstChild(expression), substitutions)
  of CallX:
    result = lowerHelperCall(lowering, expression, substitutions)
  of ModX:
    lowerError(expression, "modulo is unsupported by tlanif; replace it with a supported expression or tlaAssume")
  else:
    lowerError(expression, "expression kind `" & $expression.exprKind & "` is not supported by tlanif")

proc lowerActionBody(lowering: var Lowering; body: NifCursor;
                     substitutions: seq[Substitution]): TlaNode
proc lowerActionCall(lowering: var Lowering; call: NifCursor): TlaNode

proc lowerIfBranch(lowering: var Lowering; branches: seq[IfBranch]; index: int;
                   substitutions: seq[Substitution]): TlaNode =
  result = node(tnInvalid)
  if index >= branches.len or branches[index].isElse:
    if index < branches.len: return lowerActionBody(lowering, branches[index].body, substitutions)
    return node(tnAnd)
  let branch = branches[index]
  result = node(tnIf, @[
    lowerExpression(lowering, branch.cond, substitutions),
    lowerActionBody(lowering, branch.body, substitutions),
    lowerIfBranch(lowering, branches, index + 1, substitutions)
  ])

proc lowerActionStatement(lowering: var Lowering; statement: NifCursor;
                          substitutions: seq[Substitution]): TlaNode =
  result = node(tnInvalid)
  case statement.stmtKind
  of AsgnS:
    let assignment = childrenSeq(statement)
    if assignment.len != 2:
      lowerError(statement, "assignment must have exactly a target and a value")
      return
    let target = assignment[0]
    let targetId = nifcore.symId(target)
    let actual = replaced(substitutions, targetId)
    var finalId = targetId
    if actual.kind in {Symbol, SymbolDef}:
      finalId = nifcore.symId(actual)
    elif actual.kind == Ident:
      finalId = lowering.proof.shortToSym.getOrDefault(actual.identText)
    if finalId notin lowering.proof.symbolTypes:
      lowerError(target, "assignment target is not a tlaInit proof variable")
      return
    result = node(tnPrime, @[
      symbolNode(finalId),
      lowerExpression(lowering, assignment[1], substitutions)
    ])
  of IfS:
    var branches: seq[IfBranch] = @[]
    for branch in statement.asIfStmt.branches: branches.add branch
    if branches.len == 0:
      lowerError(statement, "if statement has no branches")
      return
    result = lowerIfBranch(lowering, branches, 0, substitutions)
  else:
    lowerError(statement, "statement kind `" & $statement.stmtKind &
      "` is unsupported in a tlaAction procedure")

proc lowerActionBody(lowering: var Lowering; body: NifCursor;
                     substitutions: seq[Substitution]): TlaNode =
  result = node(tnAnd)
  if body.kind != TagLit:
    lowerError(body, "action procedure body is not a statement list")
    return
  for statement in body.children:
    result.children.add lowerActionStatement(lowering, statement, substitutions)

proc lowerActionCall(lowering: var Lowering; call: NifCursor): TlaNode =
  ## Only procedures reachable from the inline tlaAction expression become
  ## transition definitions. Their ordinary Nim declarations need no marker.
  result = node(tnInvalid)
  let parts = childrenSeq(call)
  if parts.len == 0:
    lowerError(call, "tlaAction expression contains an empty call")
    return
  let actionName = shortName(parts[0])
  var argumentTypes: seq[string] = @[]
  for i in 1 ..< parts.len:
    let stateId = lowering.proof.shortToSym.getOrDefault(shortName(parts[i]))
    if stateId == SymId(0):
      lowerError(parts[i], "action arguments must name tlaInit proof variables")
      return
    argumentTypes.add lowering.proof.symbolTypes.getOrDefault(stateId, "")
  let declaration = resolveRoutine(lowering, actionName, argumentTypes, call)
  if not declaration.hasMore: return
  let routine = asRoutine(declaration)
  let id = nifcore.symId(routine.name)
  if declaration.stmtKind != ProcS:
    lowerError(parts[0], "action call `" & actionName & "` must resolve to a procedure")
    return
  if id notin lowering.proof.usedActions: lowering.proof.usedActions.add id
  var substitutions: seq[Substitution] = @[]
  var argumentIndex = 1
  for parameter in routine.params.children:
    if argumentIndex >= parts.len:
      lowerError(call, "action `" & actionName & "` received too few arguments")
      return
    substitutions.add (nifcore.symId(asLocal(parameter).name), parts[argumentIndex])
    inc argumentIndex
  if argumentIndex != parts.len:
    lowerError(call, "action `" & actionName & "` received too many arguments")
    return
  lowerActionBody(lowering, routine.body, substitutions)

proc lowerAction(lowering: var Lowering; expression: NifCursor): TlaNode =
  result = node(tnInvalid)
  if expression.kind == TagLit and expression.exprKind == InfixX:
    let parts = childrenSeq(expression)
    if parts.len == 3 and shortName(parts[0]) == "or":
      return node(tnOr, @[
        lowerAction(lowering, parts[1]),
        lowerAction(lowering, parts[2])
      ])
  if expression.kind == TagLit and expression.exprKind == CallX:
    return lowerActionCall(lowering, expression)
  lowerError(expression, "expected a tlaAction call or an `or` of tlaAction calls")

proc lowerInvariant(lowering: var Lowering; declaration: NifCursor;
                    checkArgs: seq[NifCursor]): TlaNode =
  ## Match check parameters to the proof's state by short name, then lower the
  ## selected routine body with the exact state SymIds collected in phase 1.
  result = node(tnInvalid)
  let routine = asRoutine(declaration)
  var substitutions: seq[Substitution] = @[]
  var parameterIndex = 0
  for parameter in routine.params.children:
    let local = asLocal(parameter)
    var actual = default(NifCursor)
    if checkArgs.len > 0:
      if parameterIndex < checkArgs.len: actual = checkArgs[parameterIndex]
      inc parameterIndex
    else:
      let stateId = lowering.proof.shortToSym.getOrDefault(shortName(local.name))
      if stateId != SymId(0):
        for state in lowering.proof.states:
          if state.id == stateId: actual = state.name
    var id = SymId(0)
    if actual.kind in {Symbol, SymbolDef}:
      id = nifcore.symId(actual)
    elif actual.kind == Ident:
      id = lowering.proof.shortToSym.getOrDefault(actual.identText)
    if id == SymId(0):
      lowerError(parameter, "tlaCheck argument does not name a tlaInit proof variable")
      continue
    for state in lowering.proof.states:
      if state.id == id:
        substitutions.add (nifcore.symId(local.name), actual)
        break
  var expression = default(NifCursor)
  for statement in routine.body.children:
    case statement.stmtKind
    of AsgnS:
      let parts = childrenSeq(statement)
      if parts.len == 2 and shortName(parts[0]) == "result": expression = parts[1]
      else: lowerError(statement, "invariant body may only assign its return value")
      break
    of RetS:
      expression = firstChild(statement)
      break
    of ResultS:
      continue
    else:
      lowerError(statement, "invariant contains an unsupported statement")
  if not expression.hasMore:
    lowerError(declaration, "invariant has no boolean return expression")
    return
  lowerExpression(lowering, expression, substitutions)

proc lowerProof*(raw: RawProof; cache: TypeCache): LoweredProof =
  ## Validate the proof shell before translating expressions. This keeps the
  ## generator independent of source AST details and rejects unknown shapes.
  result = LoweredProof(source: raw, name: raw.name, init: node(tnInvalid),
    next: node(tnInvalid), invariant: node(tnInvalid), intermediate: @[])
  if raw.states.len == 0:
    lowerError(raw.function, "tlaCheck proof has no variables marked tlaInit")
    return
  if not raw.specMark.hasMore:
    lowerError(raw.function, "proof function is missing its tlaSpec declaration")
    return
  if not raw.checkMark.hasMore:
    lowerError(raw.function, "proof function is missing its tlaCheck declaration")
    return

  var lowering = Lowering(proof: raw, cache: cache, nextGenerated: 0, callStack: @[])
  ## The inline tlaAction pragma declares Next and the action expression. The
  ## referenced procedures are resolved here; they carry no TLA-specific marker.
  if not raw.actionMark.hasMore:
    lowerError(raw.function, "proof function is missing its inline tlaAction declaration")
    return
  let actionExpr = annotationExpr(raw.actionMark)
  let actionParts = childrenSeq(actionExpr)
  if actionExpr.exprKind != InfixX or actionParts.len != 3 or shortName(actionParts[0]) != "=>":
    lowerError(raw.actionMark, "tlaAction must have the form `Next => ActionCall`")
    return
  let specExpr = annotationExpr(raw.specMark)
  let specParts = childrenSeq(specExpr)
  if specExpr.exprKind != InfixX or specParts.len != 3 or shortName(specParts[0]) != "and":
    lowerError(raw.specMark, "tlaSpec must have the form `Init and alwaysStutter(Next, stateTuple)`")
    return
  let stutterExpr = specParts[2]
  let stutterParts = childrenSeq(stutterExpr)
  if stutterExpr.exprKind != CallX or stutterParts.len != 3 or
      shortName(stutterParts[0]) != "alwaysStutter":
    lowerError(stutterExpr, "tlaSpec must use exactly `alwaysStutter(Next, stateTuple)`")
    return
  if shortName(stutterParts[1]) != shortName(actionParts[1]):
    lowerError(stutterParts[1], "alwaysStutter must refer to the Next name declared by tlaAction")
    return
  let stateTuple = stutterParts[2]
  if stateTuple.exprKind != TupX:
    lowerError(stateTuple, "alwaysStutter second argument must be a tuple of tlaInit variables")
    return
  let tupleItems = childrenSeq(stateTuple)
  if tupleItems.len != raw.states.len:
    lowerError(stateTuple, "alwaysStutter tuple must contain every tlaInit variable exactly once")
    return
  for index, state in raw.states:
    if shortName(tupleItems[index]) != shortName(state.name):
      lowerError(tupleItems[index], "alwaysStutter tuple does not match the tlaInit variable order")
      return
  let checkExpr = annotationExpr(raw.checkMark)
  var checkParts: seq[NifCursor] = @[]
  var invariantName = shortName(checkExpr)
  if checkExpr.kind == TagLit and checkExpr.exprKind == CallX:
    checkParts = childrenSeq(checkExpr)
    if checkParts.len > 0: invariantName = shortName(checkParts[0])
  elif checkExpr.kind notin {Ident, Symbol, SymbolDef}:
    lowerError(checkExpr, "tlaCheck must name an invariant or call it with proof-state variables")
    return
  var invariantTypes: seq[string] = @[]
  if checkParts.len > 0:
    for index in 1 ..< checkParts.len:
      invariantTypes.add expressionType(lowering, checkParts[index], @[])
  else:
    for state in raw.states: invariantTypes.add state.typeName
  if checkParts.len > 0 and checkParts.len - 1 != raw.states.len:
    lowerError(checkExpr, "tlaCheck must pass one argument for every tlaInit proof variable")
    return
  let invariantDecl = resolveRoutine(lowering, invariantName, invariantTypes, raw.checkMark)
  if not invariantDecl.hasMore: return
  if not findPragma(asRoutine(invariantDecl).pragmas, "tlaInv").hasMore:
    lowerError(raw.checkMark, "tlaCheck must name a procedure marked tlaInv")
    return
  lowering.proof.checkedRoutine = nifcore.symId(asRoutine(invariantDecl).name)

  result.name = raw.name
  result.source = lowering.proof
  result.init = node(tnAnd)
  for state in raw.states:
    result.init.children.add node(tnPrime, @[
      symbolNode(state.id), lowerExpression(lowering, state.initial, @[])
    ])
  result.next = lowerAction(lowering, actionParts[2])
  var checkArgs: seq[NifCursor] = @[]
  if checkParts.len > 1:
    for index in 1 ..< checkParts.len: checkArgs.add checkParts[index]
  result.invariant = lowerInvariant(lowering, invariantDecl, checkArgs)
  result.intermediate = lowering.intermediate
