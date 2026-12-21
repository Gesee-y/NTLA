## Phase 2 lowers only normalized CIR nodes. Every expression and statement
## reaches lowerNode, which returns the value AST serialized for tlanif.
import std/[strutils, tables]
import plugins
import ./[collect, errors, global, ir, proofmodel, types]

type
  Lowering = object
    proof: RawProof
    cache: TypeCache
    formalState: Table[SymId, SymId]
    callStack: seq[SymId]
    intermediate: seq[TlaDefinition]

proc lowerError(node: CIRNode; message: string) =
  reportError(node.info, message & "\n  IR snippet: " & renderIR(node))

proc operation(name: string; operands: varargs[TlaNode]): TlaNode =
  result = node(tnOperator)
  result.op = name
  for operand in operands: result.children.add operand

proc mappedId(lowering: Lowering; id: SymId): SymId =
  lowering.formalState.getOrDefault(id, id)

proc idOf(lowering: Lowering; symbol: CIRNode): SymId =
  if symbol.kind != cnkSym: return SymId(0)
  let id = if symbol.symId == SymId(0):
    lowering.proof.shortToSym.getOrDefault(symbol.shortName)
  else:
    symbol.symId
  mappedId(lowering, id)

proc expressionType(lowering: Lowering; value: CIRNode): string =
  case value.kind
  of cnkSym:
    lowering.proof.symbolTypes.getOrDefault(idOf(lowering, value), "")
  of cnkRSym: value.name
  of cnkIntLit, cnkUintLit: "int"
  of cnkBoolLit: "bool"
  of cnkInfix:
    if value.args.len == 3 and value.args[0].name in ["==", "!=", "<", "<=", ">", ">=", "and", "or"]: "bool"
    elif value.args.len > 1: expressionType(lowering, value.args[1])
    else: ""
  of cnkPrefix:
    if value.args.len > 1: expressionType(lowering, value.args[1]) else: ""
  of cnkCall:
    if value.args.len == 0: return ""
    var types: seq[string] = @[]
    for index in 1 ..< value.args.len: types.add expressionType(lowering, value.args[index])
    let tid = lowering.cache.resolveProcOverload(value.args[0].shortName, types)
    if tid >= 0 and tid < lowering.cache.instances.len: lowering.cache.instances[tid].returnType else: ""
  else: ""

proc resolve(lowering: var Lowering; call: CIRNode): CIRNode =
  if call.args.len == 0: return CIRNode(kind: cnkNone)
  let name = call.args[0].shortName
  var argumentTypes: seq[string] = @[]
  for index in 1 ..< call.args.len: argumentTypes.add expressionType(lowering, call.args[index])
  let index = lowering.cache.resolveProcOverload(name, argumentTypes)
  if index < 0 or index >= lowering.cache.instances.len:
    lowerError(call, "cannot resolve `" & name & "` for argument types [" &
      argumentTypes.join(", ") & "]; add a tlaAssume mapping for this expression")
    return CIRNode(kind: cnkNone)
  let instance = lowering.cache.instances[index]
  let id = getSymId(instance.name)
  lowering.proof.overloadToSym[name & "(" & argumentTypes.join(",") & ")"] = id
  lowering.proof.shortToSym[name] = id
  lowering.proof.symbolNames[id] = instance.name
  lowering.proof.symbolTypes[id] = instance.returnType
  if id notin lowering.proof.usedFunctions: lowering.proof.usedFunctions.add id
  lowering.proof.declarations.getOrDefault(id, CIRNode(kind: cnkNone))

proc sameExpr(lowering: Lowering; a, b: CIRNode): bool =
  if a.kind != b.kind: return false
  case a.kind
  of cnkSym:
    idOf(lowering, a) == idOf(lowering, b) or a.shortName == b.shortName
  of cnkIntLit: a.intVal == b.intVal
  of cnkUintLit: a.uintVal == b.uintVal
  of cnkBoolLit: a.boolVal == b.boolVal
  of cnkFloatLit: a.floatVal == b.floatVal
  of cnkCharLit: a.charVal == b.charVal
  else:
    if a.args.len != b.args.len: return false
    for index in 0 ..< a.args.len:
      if not sameExpr(lowering, a.args[index], b.args[index]): return false
    true

proc assumption(lowering: Lowering; node: CIRNode): CIRNode =
  for mapping in lowering.proof.assumptions:
    if sameExpr(lowering, mapping.source, node): return mapping.replacement
  CIRNode(kind: cnkNone)

proc bindStateArguments(lowering: var Lowering; declaration, call: CIRNode): bool =
  ## Parameter references keep their own SymIds; this table resolves only
  ## formal state parameters to state symbols, without rewriting expressions.
  if declaration.args.len < 4 or declaration.args[1].kind != cnkParams:
    lowerError(call, "resolved declaration has no parameter signature")
    return false
  let parameters = declaration.args[1].args
  if parameters.len != call.args.len - 1:
    lowerError(call, "call argument count does not match the resolved declaration")
    return false
  for index, parameter in parameters:
    let actual = call.args[index + 1]
    if actual.kind != cnkSym:
      lowerError(actual, "call argument must name a tlaInit proof variable")
      return false
    let id = idOf(lowering, actual)
    if lowering.proof.symbolTypes.getOrDefault(id, "").len == 0:
      lowerError(actual, "call argument does not name a tlaInit proof variable")
      return false
    lowering.formalState[parameter.args[0].symId] = id
  true

proc collectPrimed(value: TlaNode; states: var seq[SymId]) =
  if value.kind == tnPrime and value.children.len > 0 and value.children[0].kind == tnSymbol:
    let id = value.children[0].symbol
    if id notin states: states.add id
  for child in value.children: collectPrimed(child, states)

proc lowerNode(lowering: var Lowering; cursor: CIRNode): TlaNode =
  ## Expressions, statements, calls and annotations all share this dispatcher.
  result = node(tnInvalid)
  let rewrite = assumption(lowering, cursor)
  if rewrite.kind != cnkNone and not sameExpr(lowering, rewrite, cursor):
    return lowerNode(lowering, rewrite)
  case cursor.kind
  of cnkSym:
    let id = idOf(lowering, cursor)
    if lowering.proof.symbolTypes.getOrDefault(id, "").len > 0: return symbolNode(id)
    lowerError(cursor, "symbol does not resolve to a tlaInit state variable")
  of cnkIntLit:
    result = node(tnInteger)
    result.integer = cursor.intVal
  of cnkUintLit:
    result = node(tnInteger)
    result.integer = BiggestInt(cursor.uintVal)
  of cnkBoolLit:
    result = node(tnBoolean)
    result.boolean = cursor.boolVal
  of cnkCall:
    if cursor.args.len == 0:
      lowerError(cursor, "empty call cannot be lowered")
      return node(tnInvalid)
    let name = cursor.args[0].shortName
    if name == "unchanged":
      result = operation("unchanged")
      for index in 1 ..< cursor.args.len:
        result.children.add lowerNode(lowering, cursor.args[index])
      return
    let callAssumption = assumption(lowering, cursor)
    if callAssumption.kind != cnkNone:
      if callAssumption.kind == cnkSym and callAssumption.shortName == "NO_ACTION":
        lowerError(cursor, "NO_ACTION is only valid for an action call")
        return node(tnInvalid)
      return lowerNode(lowering, callAssumption)
    let declaration = resolve(lowering, cursor)
    if declaration.kind != cnkFuncDef: return node(tnInvalid)
    let id = declaration.args[0].symId
    if id in lowering.callStack:
      lowerError(cursor, "recursive function or action `" & name & "` is unsupported")
      return node(tnInvalid)
    let isAction = declaration.args[2].name == "void"
    if not bindStateArguments(lowering, declaration, cursor): return node(tnInvalid)
    lowering.callStack.add id
    let body = lowerNode(lowering, declaration.args[3])
    lowering.callStack.setLen(lowering.callStack.len - 1)
    if isAction:
      if id notin lowering.proof.usedActions: lowering.proof.usedActions.add id
      result = body
      var changed: seq[SymId] = @[]
      collectPrimed(body, changed)
      for state in lowering.proof.states:
        if state.id notin changed: result.children.add operation("unchanged", symbolNode(state.id))
    else:
      let generatedId = genSym()
      lowering.intermediate.add TlaDefinition(name: name & "_" & lowering.proof.name,
        id: generatedId, body: body)
      result = symbolNode(generatedId)
  of cnkInfix:
    if cursor.args.len != 3:
      lowerError(cursor, "infix node does not have two operands")
      return node(tnInvalid)
    let op = cursor.args[0].name
    let mapped = case op
      of "and": "and"
      of "or": "or"
      of "==", "=": "eq"
      of "!=", "<>": "neq"
      of "<": "lt"
      of "<=": "le"
      of ">": "gt"
      of ">=": "ge"
      of "+": "plus"
      of "-": "minus"
      of "*": "mul"
      of "div", "/": "div"
      else: ""
    if mapped.len == 0:
      lowerError(cursor, "operator `" & op & "` is unsupported by tlanif; add a tlaAssume mapping")
      return node(tnInvalid)
    if mapped == "or": return node(tnOr, @[lowerNode(lowering, cursor.args[1]), lowerNode(lowering, cursor.args[2])])
    return operation(mapped, lowerNode(lowering, cursor.args[1]), lowerNode(lowering, cursor.args[2]))
  of cnkPrefix:
    if cursor.args.len == 2 and cursor.args[0].name == "not":
      return operation("not", lowerNode(lowering, cursor.args[1]))
    lowerError(cursor, "prefix operator is unsupported by tlanif; add a tlaAssume mapping")
  of cnkAsgn:
    if cursor.args.len != 2:
      lowerError(cursor, "assignment needs a target and a value")
      return node(tnInvalid)
    if cursor.args[0].shortName == "result": return lowerNode(lowering, cursor.args[1])
    let id = idOf(lowering, cursor.args[0])
    if lowering.proof.symbolTypes.getOrDefault(id, "").len == 0:
      lowerError(cursor.args[0], "assignment target is not a tlaInit proof variable")
      return node(tnInvalid)
    return node(tnPrime, @[symbolNode(id), lowerNode(lowering, cursor.args[1])])
  of cnkStmtList, cnkSection:
    result = node(tnAnd)
    var index = 0
    while index < cursor.args.len:
      let child = cursor.args[index]
      if child.kind == cnkTlaAssume and child.args.len > 0:
        let mapping = child.args[0]
        if mapping.kind == cnkInfix and mapping.args.len == 3 and mapping.args[0].name == "=>":
          if index + 1 >= cursor.args.len or not sameExpr(lowering, mapping.args[1], cursor.args[index + 1]):
            lowerError(child, "tlaAssume source does not match the following statement")
          elif mapping.args[2].shortName != "NO_ACTION":
            result.children.add lowerNode(lowering, mapping.args[2])
          index += 2
          continue
        if index + 1 < cursor.args.len: result.children.add lowerNode(lowering, mapping)
        index += 2
        continue
      result.children.add lowerNode(lowering, child)
      inc index
  of cnkIfStmt:
    result = node(tnAnd)
    for index in countdown(cursor.args.high, 0):
      let branch = cursor.args[index]
      if branch.kind == cnkElse:
        result = lowerNode(lowering, branch.args[0])
      elif branch.kind == cnkElifBranch and branch.args.len == 2:
        result = node(tnIf, @[lowerNode(lowering, branch.args[0]), lowerNode(lowering, branch.args[1]), result])
      else:
        lowerError(branch, "unsupported if branch in action body")
  of cnkReturnStmt:
    if cursor.args.len > 0 and cursor.args[0].shortName == "result": return node(tnInvalid)
    if cursor.args.len > 0: return lowerNode(lowering, cursor.args[0])
    lowerError(cursor, "return without an expression cannot form a proof expression")
  of cnkVarTy:
    if cursor.args.len > 0 and cursor.args[0].args.len > 0 and cursor.args[0].args[0].shortName == "result":
      return node(tnInvalid)
    lowerError(cursor, "local declarations inside a proof action need a tlaAssume mapping")
  of cnkTlaAssume:
    if cursor.args.len > 0: return lowerNode(lowering, cursor.args[0])
    lowerError(cursor, "tlaAssume has no expression")
  else:
    lowerError(cursor, "CIR node `" & $cursor.kind & "` cannot be represented by tlanif; add a tlaAssume mapping")

proc lowerProof*(raw: RawProof; cache: TypeCache): LoweredProof =
  result = LoweredProof(source: raw, name: raw.name,
    nextName: "Next_" & raw.name, invariantName: "Inv_" & raw.name,
    init: node(tnInvalid), next: node(tnInvalid), invariant: node(tnInvalid), intermediate: @[])
  if raw.specMark.kind != cnkTlaSpec or raw.specMark.args.len == 0:
    lowerError(raw.function, "proof function is missing a valid tlaSpec")
    return
  if raw.checkMark.kind != cnkTlaCheck or raw.checkMark.args.len == 0:
    lowerError(raw.function, "proof function is missing a valid tlaCheck")
    return
  var lowering = Lowering(proof: raw, cache: cache,
    formalState: initTable[SymId, SymId](), callStack: @[], intermediate: @[])
  let spec = raw.specMark.args[0]
  if spec.kind != cnkInfix or spec.args.len != 3 or spec.args[0].name != "and":
    lowerError(raw.specMark, "tlaSpec must have the form `Init and NextRelation`")
    return
  var transition = spec.args[2]
  if transition.kind == cnkCall and transition.args.len == 3 and transition.args[0].shortName == "alwaysStutter":
    let nextRef = transition.args[1]
    let stateTuple = transition.args[2]
    if stateTuple.kind != cnkSection or stateTuple.args.len != raw.states.len:
      lowerError(stateTuple, "alwaysStutter must list every tlaInit variable in its state tuple")
      return
    for index, state in raw.states:
      if stateTuple.args[index].shortName != state.name.shortName:
        lowerError(stateTuple.args[index], "alwaysStutter tuple does not match tlaInit variable order")
        return
    if nextRef.kind in {cnkSym, cnkRSym}:
      if raw.actionMark.kind != cnkTlaAction or raw.actionMark.args.len == 0:
        lowerError(nextRef, "a named alwaysStutter action needs a matching tlaAction alias")
        return
      let alias = raw.actionMark.args[0]
      if alias.kind != cnkInfix or alias.args.len != 3 or alias.args[0].name != "=>" or
          alias.args[1].shortName != nextRef.shortName:
        lowerError(raw.actionMark, "tlaAction alias must name the Next symbol used by alwaysStutter")
        return
      transition = alias.args[2]
    else:
      transition = nextRef
  result.init = node(tnAnd)
  for state in raw.states:
    result.init.children.add node(tnPrime, @[symbolNode(state.id), lowerNode(lowering, state.initial)])
  result.next = lowerNode(lowering, transition)
  let check = raw.checkMark.args[0]
  if check.kind == cnkCall:
    let declaration = resolve(lowering, check)
    if declaration.kind == cnkFuncDef:
      result.invariantName = declaration.args[0].shortName
      if bindStateArguments(lowering, declaration, check):
        lowering.callStack.add declaration.args[0].symId
        result.invariant = lowerNode(lowering, declaration.args[3])
        lowering.callStack.setLen(lowering.callStack.len - 1)
  else:
    result.invariant = lowerNode(lowering, check)
  result.source = lowering.proof
  result.intermediate = lowering.intermediate
