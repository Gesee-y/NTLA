import plugins
import nifcore
import std/[hashes, os, osproc, strutils, syncio, tables]
import ./[errors, global, types]

const NtlaPragmas = ["tlaAction", "tlaInit", "tlaSpec", "tlaInv", "tlaCheck", "tlaAssume"]

type
  StateVar = object
    name: NifCursor
    id: SymId
    typeName: string
    initial: NifCursor

  Proof = object
    function: NifCursor
    states: seq[StateVar]
    shortToSym: Table[string, SymId]
    symbolNames: Table[SymId, string]
    symbolTypes: Table[SymId, string]

  Substitutions = seq[(SymId, SymId)]

proc shortName(n: NifCursor): string =
  if n.kind in {Symbol, SymbolDef}: n.symText.split('.')[0]
  elif n.kind == Ident: n.identText
  else: ""

proc isNtlaPragma(n: NifCursor): bool =
  if n.kind != TagLit or not n.renderNode.startsWith("(pragma "): return false
  let name = firstChild(n)
  name.kind in {Symbol, SymbolDef} and name.symText.split('.')[0] in NtlaPragmas

proc copyWithoutNtlaPragmas(outTree: var NifBuilder; input: var NifCursor) =
  if not input.hasMore: return
  if input.isNtlaPragma:
    input.skip()
    return
  if input.kind != TagLit:
    outTree.takeTree(input)
    return
  outTree.copyInto(input):
    while input.hasMore:
      copyWithoutNtlaPragmas(outTree, input)

proc findPragma(root: NifCursor; wanted: string): NifCursor =
  result = default(NifCursor)
  if root.isNtlaPragma and firstChild(root).symText.split('.')[0] == wanted:
    return root
  if root.kind == TagLit:
    for child in root.children:
      result = findPragma(child, wanted)
      if result.hasMore: return

proc annotationExpr(pragma: NifCursor): NifCursor =
  result = default(NifCursor)
  if pragma.kind != TagLit: return
  var c = firstChild(pragma)
  skip c # pragma name
  if c.hasMore: result = c

proc getChildren(n: NifCursor): seq[NifCursor] =
  result = @[]
  for child in n.children: result.add child

proc indexDeclarations(module: NifCursor; cache: var TypeCache) =
  cache.collectTypeDecls(module)
  for child in module.children:
    if child.stmtKind in {ProcS, FuncS}:
      let nameNode = asRoutine(child).name
      let name = nameNode.symText
      let id = nifcore.symId(nameNode)
      addSym(name, id)
      addDecl(id, child)

proc resolveRoutine(cache: TypeCache; name: string;
                    argumentTypes: openArray[string]): NifCursor =
  result = default(NifCursor)
  let typeId = cache.resolveProcOverload(name, argumentTypes)
  if typeId < 0 or typeId >= cache.instances.len: return
  let symbol = cache.instances[typeId].name
  let symId = getSymId(symbol)
  if hasDecl(symId): result = getDecl(symId)

proc findStateVars(main: NifCursor): seq[StateVar] =
  result = @[]
  let routine = asRoutine(main)
  if routine.body.kind != TagLit: return
  for stmt in routine.body.children:
    if stmt.stmtKind == VarS:
      let local = asLocal(stmt)
      if findPragma(local.pragmas, "tlaInit").hasMore:
        result.add StateVar(name: local.name, id: nifcore.symId(local.name),
          typeName: getTypeName(local.typ), initial: local.val)

proc initProof(function: NifCursor): Proof =
  result = Proof(function: function, shortToSym: initTable[string, SymId](),
    symbolNames: initTable[SymId, string](), symbolTypes: initTable[SymId, string]())
  result.states = findStateVars(function)
  for state in result.states:
    result.shortToSym[shortName(state.name)] = state.id
    result.symbolNames[state.id] = state.name.symText
    result.symbolTypes[state.id] = state.typeName

proc findActionCalls(n: NifCursor; outCalls: var seq[NifCursor]) =
  if n.kind != TagLit: return
  if n.renderNode.startsWith("(call "):
    outCalls.add n
    return
  for child in n.children:
    findActionCalls(child, outCalls)

proc lookupState(proof: Proof; name: string): SymId =
  proof.shortToSym.getOrDefault(name)

proc substitute(subs: Substitutions; symbol: SymId): SymId =
  for pair in subs:
    if pair[0] == symbol: return pair[1]
  symbol

proc emitExpr(outTree: var NifBuilder; n: NifCursor; subs: Substitutions)

proc emitInfix(outTree: var NifBuilder; n: NifCursor; subs: Substitutions) =
  let c = n.getChildren
  if c.len < 3:
    reportError(n.info, "NTLA expected a binary operator expression")
    return
  let op = shortName(c[0])
  let tag = case op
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
    of "mod":
      reportError(c[0].info, "tlanif does not support Nim's `mod` operator; add a tlaAssume rule")
      return
    else:
      reportError(c[0].info, "NTLA does not support operator `" & op & "`")
      return
  outTree.openTree(tag, n.info)
  emitExpr(outTree, c[1], subs)
  emitExpr(outTree, c[2], subs)
  outTree.closeTree()

proc emitExpr(outTree: var NifBuilder; n: NifCursor; subs: Substitutions) =
  if n.kind == Symbol:
    outTree.addSymUse(substitute(subs, nifcore.symId(n)), n.info)
    return
  if n.kind == Ident:
    reportError(n.info, "NTLA cannot resolve an untyped identifier outside a proof's short-name map")
    return
  if n.kind == IntLit:
    outTree.addIntLit(n.intValue)
    return
  if n.kind != TagLit:
    reportError(n.info, "NTLA encountered a literal or expression it cannot lower")
    return

  let rendered = n.renderNode
  if rendered.startsWith("(infix "):
    emitInfix(outTree, n, subs)
    return
  if n.exprKind in {TrueX, FalseX}:
    outTree.openTree(if n.exprKind == TrueX: "true" else: "false", n.info)
    outTree.closeTree()
    return
  if n.exprKind == ExprX:
    emitExpr(outTree, firstChild(n), subs)
    return
  if n.exprKind == ModX:
    reportError(n.info, "tlanif does not support Nim's `mod` operator; add a tlaAssume rule")
    return
  if n.exprKind in {AddX, SubX, MulX, DivX, EqX, NeqX, LeX, LtX}:
    let op = asBinaryOp(n)
    let tag = case n.exprKind
      of AddX: "plus"
      of SubX: "minus"
      of MulX: "mul"
      of DivX: "div"
      of EqX: "eq"
      of NeqX: "neq"
      of LeX: "le"
      of LtX: "lt"
      else: ""
    outTree.openTree(tag, n.info)
    emitExpr(outTree, op.operand1, subs)
    emitExpr(outTree, op.operand2, subs)
    outTree.closeTree()
    return
  if n.exprKind in {AndX, OrX}:
    outTree.openTree(if n.exprKind == AndX: "and" else: "or", n.info)
    for child in n.children: emitExpr(outTree, child, subs)
    outTree.closeTree()
    return
  if n.exprKind == NotX:
    outTree.openTree("not", n.info)
    emitExpr(outTree, firstChild(n), subs)
    outTree.closeTree()
    return
  reportError(n.info, "NTLA does not support this expression: " & rendered)

proc emitActionBody(outTree: var NifBuilder; body: NifCursor; subs: Substitutions)
proc emitActionStmt(outTree: var NifBuilder; stmt: NifCursor; subs: Substitutions)

proc emitIfBranches(outTree: var NifBuilder; branches: seq[IfBranch]; index: int;
                    info: LineInfo; subs: Substitutions) =
  if index >= branches.len or branches[index].isElse:
    if index < branches.len: emitActionBody(outTree, branches[index].body, subs)
    else:
      outTree.openTree("and", info)
      outTree.closeTree()
    return
  let branch = branches[index]
  outTree.openTree("if", info)
  emitExpr(outTree, branch.cond, subs)
  emitActionBody(outTree, branch.body, subs)
  emitIfBranches(outTree, branches, index + 1, info, subs)
  outTree.closeTree()

proc emitActionStmt(outTree: var NifBuilder; stmt: NifCursor; subs: Substitutions) =
  case stmt.stmtKind
  of AsgnS:
    let parts = stmt.getChildren
    if parts.len != 2:
      reportError(stmt.info, "NTLA cannot lower this assignment")
    else:
      outTree.openTree("prime", stmt.info)
      outTree.addSymUse(substitute(subs, nifcore.symId(parts[0])), parts[0].info)
      emitExpr(outTree, parts[1], subs)
      outTree.closeTree()
  of IfS:
    var branches: seq[IfBranch] = @[]
    for branch in stmt.asIfStmt.branches: branches.add branch
    if branches.len == 0:
      reportError(stmt.info, "NTLA cannot lower an empty if statement")
    else:
      emitIfBranches(outTree, branches, 0, stmt.info, subs)
  else:
    reportError(stmt.info, "NTLA action contains an unsupported statement")

proc emitActionBody(outTree: var NifBuilder; body: NifCursor; subs: Substitutions) =
  outTree.openTree("and", body.info)
  if body.kind == TagLit:
    for stmt in body.children:
      if stmt.stmtKind notin {ResultS, RetS}:
        emitActionStmt(outTree, stmt, subs)
  outTree.closeTree()

proc emitActionCall(outTree: var NifBuilder; call: NifCursor;
                    proof: Proof; cache: TypeCache) =
  let callChildren = call.getChildren
  if callChildren.len == 0:
    reportError(call.info, "NTLA found an empty action call")
    return
  var argumentSymbols: seq[SymId] = @[]
  var argumentTypes: seq[string] = @[]
  for i in 1 ..< callChildren.len:
    let id = lookupState(proof, shortName(callChildren[i]))
    if id == SymId(0):
      reportError(callChildren[i].info, "NTLA action argument is not a tlaInit state variable")
      return
    argumentSymbols.add id
    argumentTypes.add proof.symbolTypes.getOrDefault(id, "")
  let routineNode = resolveRoutine(cache, shortName(callChildren[0]), argumentTypes)
  if not routineNode.hasMore:
    reportError(call.info, "NTLA cannot resolve an overload of action `" & shortName(callChildren[0]) & "` for these argument types")
    return
  let routine = asRoutine(routineNode)
  var substitutions: Substitutions = @[]
  var argIndex = 0
  for param in routine.params.children:
    let paramName = asLocal(param).name
    if argIndex >= argumentSymbols.len:
      reportError(call.info, "NTLA action call has too few arguments")
      return
    substitutions.add (nifcore.symId(paramName), argumentSymbols[argIndex])
    inc argIndex

  if routine.body.kind != TagLit:
    reportError(routineNode.info, "NTLA action must have a body")
    return
  emitActionBody(outTree, routine.body, substitutions)

proc emitActionTree(outTree: var NifBuilder; n: NifCursor;
                    proof: Proof; cache: TypeCache) =
  if n.kind == TagLit and n.renderNode.startsWith("(infix "):
    let c = n.getChildren
    if c.len >= 3 and shortName(c[0]) == "or":
      outTree.openTree("or", n.info)
      emitActionTree(outTree, c[1], proof, cache)
      emitActionTree(outTree, c[2], proof, cache)
      outTree.closeTree()
      return
  if n.kind == TagLit and n.renderNode.startsWith("(call "):
    emitActionCall(outTree, n, proof, cache)
  else:
    reportError(n.info, "NTLA expected an action call or an `or` of action calls")

proc emitInvariant(outTree: var NifBuilder; invRoutine: NifCursor;
                   proof: Proof; cache: TypeCache) =
  let routine = asRoutine(invRoutine)
  if cache.typeKind(routine.name.symText) != ProcType:
    reportError(invRoutine.info, "NTLA invariant is not present in the type cache")
  var substitutions: Substitutions = @[]
  for param in routine.params.children:
    let name = asLocal(param).name
    let state = lookupState(proof, shortName(name))
    if state == SymId(0):
      reportError(param.info, "NTLA invariant parameter has no tlaInit variable with the same name")
    else:
      substitutions.add (nifcore.symId(name), state)
  var found = false
  for stmt in routine.body.children:
    if stmt.stmtKind == AsgnS:
      let parts = stmt.getChildren
      if parts.len == 2 and shortName(parts[0]) == "result":
        emitExpr(outTree, parts[1], substitutions)
        found = true
        break
  if not found:
    reportError(invRoutine.info, "NTLA invariant must return a boolean expression")

proc generateProof(module, proofNode: NifCursor; cache: TypeCache): NifBuilder =
  result = createTree()
  let proofRoutine = asRoutine(proofNode)
  let proof = initProof(proofNode)
  let states = proof.states
  if states.len == 0:
    reportError(proofNode.info, "NTLA proof function has no variables marked tlaInit")
    return
  let actionMark = findPragma(proofRoutine.body, "tlaAction")
  let actionExpr = annotationExpr(actionMark)
  let actionParts = actionExpr.getChildren
  if actionParts.len < 3 or shortName(actionParts[0]) != "=>":
    reportError(actionMark.info, "tlaAction must have the form `Next => action`")
    return
  let nextName = shortName(actionParts[1])
  let specMark = findPragma(proofRoutine.body, "tlaSpec")
  let specExpr = annotationExpr(specMark)
  let specParts = specExpr.getChildren
  if specParts.len < 2:
    reportError(specMark.info, "tlaSpec needs an Init and Next expression")
    return
  let initName = shortName(specParts[1])
  let checkMark = findPragma(proofRoutine.body, "tlaCheck")
  let checkExpr = annotationExpr(checkMark)
  let invName = shortName(checkExpr)
  var invariantTypes: seq[string] = @[]
  for state in states: invariantTypes.add state.typeName
  let invRoutine = resolveRoutine(cache, invName, invariantTypes)
  if not invRoutine.hasMore or not findPragma(asRoutine(invRoutine).pragmas, "tlaInv").hasMore:
    reportError(checkMark.info, "tlaCheck must name a procedure marked tlaInv")
    return

  let suffix = proofRoutine.name.symText.split('.')[^1]
  let proofScope = shortName(proofRoutine.name)
  let initDef = initName & "_" & proofScope & ".0." & suffix
  let nextDef = nextName & "_" & proofScope & ".0." & suffix
  let invDef = invName & "_" & proofScope & ".0." & suffix
  result.openTree("stmts", proofNode.info)
  result.openTree("variables", proofNode.info)
  for state in states: result.addSymUse(state.id, state.name.info)
  result.closeTree()

  result.openTree("def", proofNode.info)
  result.addSymDef(initDef, proofNode.info)
  result.openTree("and", proofNode.info)
  for state in states:
    result.openTree("prime", state.name.info)
    result.addSymUse(state.id, state.name.info)
    emitExpr(result, state.initial, @[])
    result.closeTree()
  result.closeTree()
  result.closeTree()

  result.openTree("def", actionMark.info)
  result.addSymDef(nextDef, actionMark.info)
  emitActionTree(result, actionParts[2], proof, cache)
  result.closeTree()

  result.openTree("def", invRoutine.info)
  result.addSymDef(invDef, invRoutine.info)
  emitInvariant(result, invRoutine, proof, cache)
  result.closeTree()

  result.openTree("spec", specMark.info)
  result.openTree("always-stutter", specMark.info)
  result.addSymUse(initDef, specMark.info)
  result.addSymUse(nextDef, specMark.info)
  result.openTree("tuple", specMark.info)
  for state in states: result.addSymUse(state.id, state.name.info)
  result.closeTree()
  result.closeTree()
  result.closeTree()

  result.openTree("check", checkMark.info)
  result.addSymUse(invDef, checkMark.info)
  result.closeTree()
  result.closeTree()

proc runProof(tree: sink NifBuilder; module: NifCursor; proofName: string): string =
  result = ""
  try:
    let proofPath = getTempDir() / ("ntla-" & proofName & "-" & $hash(module.renderNode) & ".nif")
    writeFile(proofPath, renderTree(tree))
    let command = "tlanif '" & proofPath & "'"
    let execution = execCmdEx(command)
    result = execution[0]
    if execution[0].len > 0: stdout.writeLine execution[0]
    if execution[1] != 0:
      reportError(module.info, "tlanif failed (exit " & $execution[1] & "): " & execution[0])
  except:
    reportError(module.info, "NTLA could not run tlanif")

proc transform(module: NifCursor): NifBuilder =
  var cache = newTypeCache()
  indexDeclarations(module, cache)
  var proofCount = 0
  for declaration in module.children:
    if declaration.stmtKind in {ProcS, FuncS}:
      let routine = asRoutine(declaration)
      if findPragma(routine.body, "tlaInit").hasMore or
          findPragma(routine.body, "tlaCheck").hasMore:
        inc proofCount
        let proof = generateProof(module, declaration, cache)
        if hasErrors(): break
        discard runProof(proof, module, shortName(routine.name))
        if hasErrors(): break
  if proofCount == 0:
    reportError(module.info, "NTLA module has no function containing tlaInit/tlaCheck proof annotations")
  if hasErrors():
    result = createTree()
    flushErrors(result)
    return

  result = createTree()
  var input = module
  copyWithoutNtlaPragmas(result, input)

saveTree transform(loadPluginInput())
