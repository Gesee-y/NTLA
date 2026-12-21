## Phase 2: resolve the source declarations and lower every reachable NIF
## expression or statement through `lowerNode`. This is the only place that
## maps Nimony AST nodes to the value AST consumed by the proof generator.
import std/[strutils, tables]
import plugins
import nifcore
import ./[collect, errors, global, proofmodel, types]

type
  Lowering = object
    proof: RawProof
    cache: TypeCache
    ## A formal parameter is associated with the state symbol passed at the
    ## call site. The source expression itself is never rewritten or copied.
    formalState: Table[SymId, SymId]
    callStack: seq[SymId]
    intermediate: seq[TlaDefinition]

proc lowerNode(lowering: var Lowering; cursor: NifCursor): TlaNode

proc operation(name: string; operands: varargs[TlaNode]): TlaNode =
  result = node(tnOperator)
  result.op = name
  for operand in operands: result.children.add operand

proc lowerError(cursor: NifCursor; message: string) =
  reportNodeError(cursor, message)

proc stateSymbol(lowering: Lowering; id: SymId): SymId =
  lowering.formalState.getOrDefault(id, id)

proc stateId(lowering: Lowering; cursor: NifCursor): SymId =
  result = SymId(0)
  if cursor.kind in {Symbol, SymbolDef}:
    return stateSymbol(lowering, nifcore.symId(cursor))
  if cursor.kind == Ident:
    return lowering.proof.shortToSym.getOrDefault(cursor.identText)

proc expressionType(lowering: var Lowering; cursor: NifCursor): string =
  if cursor.kind == IntLit: return "int"
  if cursor.kind in {Ident, Symbol, SymbolDef}:
    let id = stateId(lowering, cursor)
    return lowering.proof.symbolTypes.getOrDefault(id, "")
  if cursor.kind != TagLit: return ""
  case cursor.exprKind
  of TrueX, FalseX, EqX, NeqX, LeX, LtX, AndX, OrX, NotX: "bool"
  of AddX, SubX, MulX, DivX:
    expressionType(lowering, asBinaryOp(cursor).operand1)
  of InfixX:
    let parts = childrenSeq(cursor)
    if parts.len < 3: return ""
    if shortName(parts[0]) in ["=", "==", "!=", "<>", "<", "<=", ">", ">=", "and", "or"]:
      return "bool"
    expressionType(lowering, parts[1])
  of CallX:
    let parts = childrenSeq(cursor)
    if parts.len == 0: return ""
    var argumentTypes: seq[string] = @[]
    for i in 1 ..< parts.len: argumentTypes.add expressionType(lowering, parts[i])
    let index = lowering.cache.resolveProcOverload(shortName(parts[0]), argumentTypes)
    if index >= 0 and index < lowering.cache.instances.len:
      return lowering.cache.instances[index].returnType
    ""
  else: ""

proc resolveRoutine(lowering: var Lowering; name: string;
                    argumentTypes: openArray[string]; at: NifCursor): NifCursor =
  ## Names inside pragmas are unversioned, so use TypeCache for overload
  ## selection and the module symbol table for the stable declaration cursor.
  let index = lowering.cache.resolveProcOverload(name, argumentTypes)
  if index < 0 or index >= lowering.cache.instances.len:
    lowerError(at, "cannot resolve `" & name & "` for argument types [" &
      argumentTypes.join(", ") & "]; add a tlaAssume mapping for this expression")
    return default(NifCursor)
  let instance = lowering.cache.instances[index]
  let id = getSymId(instance.name)
  if not hasDecl(id):
    lowerError(at, "resolved declaration for `" & name & "` is missing from the module symbol table")
    return default(NifCursor)
  lowering.proof.overloadToSym[name & "(" & argumentTypes.join(",") & ")"] = id
  lowering.proof.shortToSym[name] = id
  lowering.proof.symbolNames[id] = instance.name
  lowering.proof.symbolTypes[id] = instance.returnType
  if id notin lowering.proof.usedFunctions: lowering.proof.usedFunctions.add id
  getDecl(id)

proc sameExpression(lowering: Lowering; source, actual: NifCursor): bool =
  ## Match a pragma expression to typed NIF by structure, accounting for
  ## overload-resolved formal symbols and Nimony's typed ModX node.
  if source.kind in {Ident, Symbol, SymbolDef} and actual.kind in {Ident, Symbol, SymbolDef}:
    let sourceName = shortName(source)
    let actualId = stateId(lowering, actual)
    let mappedName = lowering.proof.symbolNames.getOrDefault(actualId, "")
    if mappedName.len > 0:
      return sourceName == mappedName.split('.')[0]
    return sourceName == shortName(actual)
  if source.kind != actual.kind: return false
  if source.kind == IntLit: return source.intValue == actual.intValue
  if source.kind != TagLit: return source.kind == DotToken
  if source.exprKind == InfixX and actual.exprKind == ModX:
    let parts = childrenSeq(source)
    if parts.len == 3 and shortName(parts[0]) == "mod":
      let binary = asBinaryOp(actual)
      return sameExpression(lowering, parts[1], binary.operand1) and
        sameExpression(lowering, parts[2], binary.operand2)
  if source.exprKind != actual.exprKind: return false
  let left = childrenSeq(source)
  let right = childrenSeq(actual)
  if left.len != right.len: return false
  for index in 0 ..< left.len:
    if not sameExpression(lowering, left[index], right[index]): return false
  true

proc assumed(lowering: Lowering; cursor: NifCursor): NifCursor =
  for mapping in lowering.proof.assumptions:
    if sameExpression(lowering, mapping.source, cursor): return mapping.replacement
  default(NifCursor)

proc isNoAction(cursor: NifCursor): bool =
  cursor.kind in {Ident, Symbol, SymbolDef} and shortName(cursor) == "NO_ACTION"

proc bindStateArguments(lowering: var Lowering; routine: Routine; call: NifCursor): bool =
  ## Action/check parameters name proof variables directly. Record symbol IDs
  ## once so all expression lowering can resolve them without AST substitution.
  let parts = childrenSeq(call)
  var parameters: seq[NifCursor] = @[]
  for parameter in routine.params.children: parameters.add parameter
  if parameters.len != parts.len - 1:
    lowerError(call, "call argument count does not match the resolved declaration")
    return false
  for index, parameter in parameters:
    let actual = parts[index + 1]
    let id = stateId(lowering, actual)
    if id notin lowering.proof.symbolTypes:
      lowerError(actual, "this call argument must name a tlaInit proof variable")
      return false
    lowering.formalState[nifcore.symId(asLocal(parameter).name)] = id
  true

proc collectPrimed(value: TlaNode; states: var seq[SymId]) =
  if value.kind == tnPrime and value.children.len > 0 and value.children[0].kind == tnSymbol:
    let id = value.children[0].symbol
    if id notin states: states.add id
  for child in value.children: collectPrimed(child, states)

proc lowerCall(lowering: var Lowering; cursor: NifCursor): TlaNode =
  let parts = childrenSeq(cursor)
  if parts.len == 0:
    lowerError(cursor, "empty call cannot be lowered")
    return node(tnInvalid)
  let name = shortName(parts[0])
  if name == "unchanged":
    result = operation("unchanged")
    for index in 1 ..< parts.len: result.children.add lowerNode(lowering, parts[index])
    return
  let rewrite = assumed(lowering, cursor)
  if rewrite.hasMore:
    if isNoAction(rewrite):
      lowerError(cursor, "NO_ACTION is valid only for an action call")
      return node(tnInvalid)
    return lowerNode(lowering, rewrite)
  var argumentTypes: seq[string] = @[]
  for index in 1 ..< parts.len: argumentTypes.add expressionType(lowering, parts[index])
  let declaration = resolveRoutine(lowering, name, argumentTypes, cursor)
  if not declaration.hasMore: return node(tnInvalid)
  let routine = asRoutine(declaration)
  let id = nifcore.symId(routine.name)
  if id in lowering.callStack:
    lowerError(cursor, "recursive function or action `" & name & "` cannot be represented in this proof")
    return node(tnInvalid)
  if declaration.stmtKind == ProcS:
    if not bindStateArguments(lowering, routine, cursor): return node(tnInvalid)
    if id notin lowering.proof.usedActions: lowering.proof.usedActions.add id
    let body = lowerNode(lowering, routine.body)
    var changed: seq[SymId] = @[]
    collectPrimed(body, changed)
    result = body
    for state in lowering.proof.states:
      if state.id notin changed: result.children.add operation("unchanged", symbolNode(state.id))
    return

  if not bindStateArguments(lowering, routine, cursor): return node(tnInvalid)
  lowering.callStack.add id
  let body = lowerNode(lowering, declaration)
  lowering.callStack.setLen(lowering.callStack.len - 1)
  let generatedId = genSym()
  lowering.intermediate.add TlaDefinition(name: name & "_" & lowering.proof.name,
    id: generatedId, body: body)
  symbolNode(generatedId)

proc lowerNode(lowering: var Lowering; cursor: NifCursor): TlaNode =
  ## All source constructs enter through this dispatcher. Expressions lower by
  ## exprKind, statements by stmtKind, and calls resolve from their declarations.
  result = node(tnInvalid)
  let rewrite = assumed(lowering, cursor)
  if rewrite.hasMore and not sameExpression(lowering, rewrite, cursor):
    return lowerNode(lowering, rewrite)

  if cursor.kind in {Ident, Symbol, SymbolDef}:
    let id = stateId(lowering, cursor)
    if id in lowering.proof.symbolTypes: return symbolNode(id)
    lowerError(cursor, "identifier does not resolve to a tlaInit variable or generated definition")
    return
  if cursor.kind == IntLit:
    result = node(tnInteger)
    result.integer = cursor.intValue
    return
  if cursor.kind != TagLit:
    lowerError(cursor, "unsupported NIF token in proof expression")
    return

  case cursor.stmtKind
  of AsgnS:
    let parts = childrenSeq(cursor)
    if parts.len != 2:
      lowerError(cursor, "assignment must have exactly a target and a value")
      return
    let id = stateId(lowering, parts[0])
    if id notin lowering.proof.symbolTypes:
      if shortName(parts[0]) == "result": return lowerNode(lowering, parts[1])
      lowerError(parts[0], "assignment target is not a tlaInit proof variable")
      return
    return node(tnPrime, @[symbolNode(id), lowerNode(lowering, parts[1])])
  of RetS:
    return lowerNode(lowering, firstChild(cursor))
  of ResultS:
    return node(tnInvalid)
  of IfS:
    var branches: seq[IfBranch] = @[]
    for branch in cursor.asIfStmt.branches: branches.add branch
    if branches.len == 0:
      lowerError(cursor, "if statement has no branches")
      return
    result = node(tnAnd)
    for index in countdown(branches.high, 0):
      let branch = branches[index]
      if branch.isElse: result = lowerNode(lowering, branch.body)
      else: result = node(tnIf, @[lowerNode(lowering, branch.cond), lowerNode(lowering, branch.body), result])
    return
  of PragmasS:
    let marker = findPragma(cursor, "tlaAssume")
    if not marker.hasMore:
      lowerError(cursor, "unsupported pragma in a proof action body")
      return
    let mapping = annotationExpr(marker)
    if mapping.exprKind == InfixX:
      let pair = childrenSeq(mapping)
      if pair.len == 3 and shortName(pair[0]) == "=>": return lowerNode(lowering, pair[2])
    return lowerNode(lowering, mapping)
  of PragmaxS:
    let parts = childrenSeq(cursor)
    if parts.len < 2 or not findPragma(parts[0], "tlaAssume").hasMore:
      lowerError(cursor, "only tlaAssume can summarize an unsupported statement block")
      return
    let expr = annotationExpr(findPragma(parts[0], "tlaAssume"))
    if expr.exprKind == InfixX:
      let pair = childrenSeq(expr)
      if pair.len == 3 and shortName(pair[0]) == "=>": return lowerNode(lowering, pair[2])
    return lowerNode(lowering, expr)
  of CallS:
    return lowerCall(lowering, cursor)
  of StmtsS:
    result = node(tnAnd)
    let statements = childrenSeq(cursor)
    var index = 0
    while index < statements.len:
      let statement = statements[index]
      if statement.stmtKind == PragmasS:
        let marker = findPragma(statement, "tlaAssume")
        if marker.hasMore:
          let mapping = annotationExpr(marker)
          if mapping.exprKind == InfixX:
            let pair = childrenSeq(mapping)
            if pair.len == 3 and shortName(pair[0]) == "=>":
              if index + 1 >= statements.len or not sameExpression(lowering, pair[1], statements[index + 1]):
                lowerError(statement, "tlaAssume source does not match the following statement")
              elif not isNoAction(pair[2]):
                result.children.add lowerNode(lowering, pair[2])
              index += 2
              continue
          if index + 1 < statements.len: result.children.add lowerNode(lowering, mapping)
          index += 2
          continue
      result.children.add lowerNode(lowering, statement)
      inc index
  of FuncS, ProcS:
    let routine = asRoutine(cursor)
    for statement in routine.body.children:
      if statement.stmtKind == AsgnS and shortName(firstChild(statement)) == "result":
        return lowerNode(lowering, childrenSeq(statement)[1])
      if statement.stmtKind == RetS: return lowerNode(lowering, firstChild(statement))
      if statement.stmtKind notin {ResultS}: discard
    lowerError(cursor, "function has no return expression that can be lowered")
  else:
    case cursor.exprKind
    of TrueX, FalseX:
      result = node(tnBoolean)
      result.boolean = cursor.exprKind == TrueX
    of InfixX:
      let parts = childrenSeq(cursor)
      if parts.len != 3:
        lowerError(cursor, "infix expression must have two operands")
        return
      let operatorName = shortName(parts[0])
      if operatorName == "or": return node(tnOr, @[lowerNode(lowering, parts[1]), lowerNode(lowering, parts[2])])
      let op = case operatorName
        of "and": "and"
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
        else: ""
      if op.len == 0:
        lowerError(parts[0], "operator `" & operatorName & "` is unsupported by tlanif; map it with tlaAssume")
        return
      return operation(op, lowerNode(lowering, parts[1]), lowerNode(lowering, parts[2]))
    of AddX, SubX, MulX, DivX, EqX, NeqX, LeX, LtX:
      let binary = asBinaryOp(cursor)
      let op = case cursor.exprKind
        of AddX: "plus"
        of SubX: "minus"
        of MulX: "mul"
        of DivX: "div"
        of EqX: "eq"
        of NeqX: "neq"
        of LeX: "le"
        of LtX: "lt"
        else: ""
      return operation(op, lowerNode(lowering, binary.operand1), lowerNode(lowering, binary.operand2))
    of AndX, OrX:
      result = node(if cursor.exprKind == AndX: tnAnd else: tnOr)
      for child in cursor.children: result.children.add lowerNode(lowering, child)
    of NotX:
      return operation("not", lowerNode(lowering, firstChild(cursor)))
    of ExprX, ParX:
      return lowerNode(lowering, firstChild(cursor))
    of CallX:
      return lowerCall(lowering, cursor)
    of ModX:
      lowerError(cursor, "modulo is unsupported by tlanif; map the expression with tlaAssume")
    else:
      lowerError(cursor, "expression kind `" & $cursor.exprKind & "` is unsupported by tlanif")

proc lowerProof*(raw: RawProof; cache: TypeCache): LoweredProof =
  ## Build one proof from its own state, specification and check expression.
  result = LoweredProof(source: raw, name: raw.name, nextName: "Next_" & raw.name,
    invariantName: "Inv_" & raw.name,
    init: node(tnInvalid), next: node(tnInvalid), invariant: node(tnInvalid),
    intermediate: @[])
  if not raw.specMark.hasMore:
    lowerError(raw.function, "proof function is missing its tlaSpec declaration")
    return
  if not raw.checkMark.hasMore:
    lowerError(raw.function, "proof function is missing its tlaCheck declaration")
    return
  var lowering = Lowering(proof: raw, cache: cache,
    formalState: initTable[SymId, SymId](), callStack: @[], intermediate: @[])

  let spec = childrenSeq(annotationExpr(raw.specMark))
  if spec.len != 3 or shortName(spec[0]) != "and":
    lowerError(raw.specMark, "tlaSpec must have the form `Init and NextRelation`")
    return
  var nextExpr = spec[2]
  if nextExpr.kind == TagLit and nextExpr.exprKind == CallX:
    let call = childrenSeq(nextExpr)
    if call.len > 0 and shortName(call[0]) == "alwaysStutter":
      if call.len != 3 or call[2].exprKind != TupX:
        lowerError(nextExpr, "alwaysStutter expects a Next relation and a tuple of proof-state variables")
        return
      let stateTuple = childrenSeq(call[2])
      if stateTuple.len != raw.states.len:
        lowerError(call[2], "alwaysStutter tuple must contain all tlaInit variables")
        return
      for index, state in raw.states:
        if shortName(stateTuple[index]) != shortName(state.name):
          lowerError(stateTuple[index], "alwaysStutter tuple does not match tlaInit variable order")
          return
      nextExpr = call[1]
      if nextExpr.kind in {Ident, Symbol, SymbolDef} and raw.actionMark.hasMore:
        let action = childrenSeq(annotationExpr(raw.actionMark))
        if action.len == 3 and shortName(action[0]) == "=>": nextExpr = action[2]
  result.init = node(tnAnd)
  for state in raw.states:
    result.init.children.add node(tnPrime, @[symbolNode(state.id), lowerNode(lowering, state.initial)])
  result.next = lowerNode(lowering, nextExpr)
  let check = annotationExpr(raw.checkMark)
  if check.kind == TagLit and check.exprKind == CallX:
    let call = childrenSeq(check)
    if call.len > 0:
      var types: seq[string] = @[]
      for i in 1 ..< call.len: types.add expressionType(lowering, call[i])
      let declaration = resolveRoutine(lowering, shortName(call[0]), types, check)
      if declaration.hasMore:
        let routine = asRoutine(declaration)
        result.invariantName = shortName(routine.name)
        if bindStateArguments(lowering, routine, check):
          lowering.callStack.add nifcore.symId(routine.name)
          result.invariant = lowerNode(lowering, declaration)
          lowering.callStack.setLen(lowering.callStack.len - 1)
  else:
    result.invariant = lowerNode(lowering, check)
  result.source = lowering.proof
  result.intermediate = lowering.intermediate
