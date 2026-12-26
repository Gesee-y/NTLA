## Phase 1 consumes only the normalized CIR tree. It indexes declarations,
## identifies proof functions, and records their state and annotation nodes.
import std/tables
import plugins
import ./[ir, proofmodel, types]

{.feature: "staticContracts".}

# Find the first instance of a marker
proc findMarker(root: CIRNode; kind: CIRNodeKind): CIRNode =
  if root.kind == kind: return root # Just the root, return it as is
  if root.isLeaf: return CIRNode(kind: cnkNone)

  for child in root.args:
    let found = findMarker(child, kind)
    if found.kind != cnkNone: return found
  CIRNode(kind: cnkNone)

# Find all the assumption node recursively
proc collectAssumptions(root: CIRNode; assumptions: var seq[TlaAssumption]) =
  if root.kind == cnkTlaAssume:
    let mapping = root.getArg(0)
    if mapping.kind == cnkInfix and mapping.getArg(0).name == "=>":
      assumptions.add TlaAssumption(source: mapping.getArg(1), replacement: mapping.getArg(2))
  if root.isLeaf: return
  for child in root.args: collectAssumptions(child, assumptions)

# Collect the variables for a raw proof
proc collectStates(root: CIRNode; proof: var RawProof) =
  if root.kind == cnkVarTy and findMarker(root, cnkTlaInit).kind != cnkNone:
    let definition = root.getArg(0)
  
    if definition.kind == cnkSymDef:
      let name = definition.getArg(0)
      let typeName = definition.getArg(1).name
      let id = name.symId
      proof.states.add StateInfo(name: name, id: id, typeName: typeName,
        initial: root.getArg(1))
      proof.shortToSym[name.shortName] = id
      proof.symbolNames[id] = name.name
      proof.symbolTypes[id] = typeName
  
  if root.isLeaf: return
  for child in root.args: collectStates(child, proof)

proc collectProof(function: CIRNode; declarations: Table[SymId, CIRNode]): RawProof =
  result = RawProof(function: function, name: function.getArg(0).shortName,
    shortToSym: initTable[string, SymId](),
    symbolNames: initTable[SymId, string](),
    symbolTypes: initTable[SymId, string](),
    usedActions: @[], usedFunctions: @[],
    overloadToSym: initTable[string, SymId](), assumptions: @[],
    declarations: declarations)
  let body = function.getArg(^1)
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
  result = CollectedModule(proofs: @[], cache: newTypeCache(), declarations: initTable[SymId, CIRNode]())
  
  indexRoutines(root, result.declarations)
  result.cache.collectTypeDecls(typeSource)
  result.strictVerify = findMarker(root, cnkTlaStrictVerify).kind != cnkNone
  
  for id, declaration in result.declarations:
    let body = declaration.getArg(^1)
    if findMarker(body, cnkTlaCheck).kind != cnkNone:
      result.proofs.add collectProof(declaration, result.declarations)
