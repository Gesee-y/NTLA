## Phase 1 consumes only the normalized CIR tree. It indexes declarations,
## identifies proof functions, and records their state and annotation nodes.
import std/tables
import plugins
import ./[ir, proofmodel, types]

proc findMarker(root: CIRNode; kind: CIRNodeKind): CIRNode =
  if root.kind == kind: return root
  if root.isLeaf: return CIRNode(kind: cnkNone)
  for child in root.args:
    let found = findMarker(child, kind)
    if found.kind != cnkNone: return found
  CIRNode(kind: cnkNone)

proc collectAssumptions(root: CIRNode; assumptions: var seq[TlaAssumption]) =
  if root.kind == cnkTlaAssume and root.args.len > 0:
    let mapping = root.args[0]
    if mapping.kind == cnkInfix and mapping.args.len == 3 and mapping.args[0].name == "=>":
      assumptions.add TlaAssumption(source: mapping.args[1], replacement: mapping.args[2])
  if root.isLeaf: return
  for child in root.args: collectAssumptions(child, assumptions)

proc collectStates(root: CIRNode; proof: var RawProof) =
  if root.kind == cnkVarTy and root.args.len >= 2:
    var isState = false
    for child in root.args:
      if child.kind == cnkTlaInit: isState = true
    if isState:
      let definition = root.args[0]
      if definition.kind == cnkSymDef and definition.args.len >= 2:
        let name = definition.args[0]
        let typeName = definition.args[1].name
        let id = name.symId
        proof.states.add StateInfo(name: name, id: id, typeName: typeName,
          initial: root.args[1])
        proof.shortToSym[name.shortName] = id
        proof.symbolNames[id] = name.name
        proof.symbolTypes[id] = typeName
  if root.isLeaf: return
  for child in root.args: collectStates(child, proof)

proc collectProof(function: CIRNode; declarations: Table[SymId, CIRNode]): RawProof =
  result = RawProof(function: function, name: function.args[0].shortName,
    shortToSym: initTable[string, SymId](),
    symbolNames: initTable[SymId, string](),
    symbolTypes: initTable[SymId, string](),
    usedActions: @[], usedFunctions: @[],
    overloadToSym: initTable[string, SymId](), assumptions: @[],
    declarations: declarations)
  let body = function.args[^1]
  collectStates(body, result)
  result.actionMark = findMarker(body, cnkTlaAction)
  result.specMark = findMarker(body, cnkTlaSpec)
  result.checkMark = findMarker(body, cnkTlaCheck)
  collectAssumptions(body, result.assumptions)

proc indexRoutines(root: CIRNode; declarations: var Table[SymId, CIRNode]) =
  if root.kind == cnkFuncDef and root.args.len >= 4:
    declarations[root.args[0].symId] = root
  if root.isLeaf: return
  for child in root.args: indexRoutines(child, declarations)

proc collectModule*(root: CIRNode; typeSource: NifCursor): CollectedModule =
  ## The shared type module alone reads NIF for overload signatures. Proof
  ## collection and lowering use CIR exclusively.
  result = CollectedModule(proofs: @[], cache: newTypeCache(),
    declarations: initTable[SymId, CIRNode]())
  indexRoutines(root, result.declarations)
  result.cache.collectTypeDecls(typeSource)
  result.strictVerify = findMarker(root, cnkTlaStrictVerify).kind != cnkNone
  for id, declaration in result.declarations:
    let body = declaration.args[^1]
    if findMarker(body, cnkTlaCheck).kind != cnkNone:
      result.proofs.add collectProof(declaration, result.declarations)
