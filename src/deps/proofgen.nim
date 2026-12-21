## Phase 3: serialize the already-validated value IR into the exact tlanif NIF
## shape. This module does no symbol lookup or source-AST interpretation.
import plugins
import nifcore
import std/strutils
import ./[collect, global, proofmodel]

proc emitNode(tree: var NifBuilder; value: TlaNode; info: LineInfo) =
  if value.kind == tnInvalid: return
  case value.kind
  of tnInvalid:
    discard
  of tnSymbol:
    if value.symbol != SymId(0): tree.addSymUse(value.symbol, info)
    else: tree.addSymUse(value.symbolText, info)
  of tnInteger:
    tree.addIntLit(value.integer)
  of tnBoolean:
    tree.openTree(if value.boolean: "true" else: "false", info)
    tree.closeTree()
  of tnOperator:
    tree.openTree(value.op, info)
    for index in 0 ..< value.children.len: emitNode(tree, value.children[index], info)
    tree.closeTree()
  of tnIf:
    tree.openTree("if", info)
    for index in 0 ..< value.children.len: emitNode(tree, value.children[index], info)
    tree.closeTree()
  of tnPrime:
    tree.openTree("prime", info)
    for index in 0 ..< value.children.len: emitNode(tree, value.children[index], info)
    tree.closeTree()
  of tnAnd, tnOr:
    tree.openTree(if value.kind == tnAnd: "and" else: "or", info)
    for index in 0 ..< value.children.len: emitNode(tree, value.children[index], info)
    tree.closeTree()
  of tnStmt, tnExtends, tnConstants, tnVariables, tnModels, tnAssign,
      tnDef, tnSpec, tnCheck, tnAlwaysStutter, tnTuple, tnCall, tnInfix,
      tnEmptySet, tnEmptySeq:
    discard

proc emitDefinition(tree: var NifBuilder; name: string; body: TlaNode; info: LineInfo) =
  tree.openTree("def", info)
  tree.addSymDef(name, info)
  emitNode(tree, body, info)
  tree.closeTree()

proc emitDefinition(tree: var NifBuilder; definition: TlaDefinition; info: LineInfo) =
  tree.openTree("def", info)
  tree.addSymDef(definition.id, info)
  emitNode(tree, definition.body, info)
  tree.closeTree()

proc generateProof*(proof: LoweredProof): NifBuilder =
  ## Serialize only the phase-2 value IR. Every definition and reference uses
  ## the proof-local short-name mapping already resolved to SymIds.
  result = createTree()
  if proof.init.kind == tnInvalid: return
  let sourceRoutine = asRoutine(proof.source.function)
  let suffix = sourceRoutine.name.symText.split('.')[^1]
  let scope = shortName(sourceRoutine.name)
  let specExpr = annotationExpr(proof.source.specMark)
  let initName = shortName(childrenSeq(specExpr)[1])
  let nextName = proof.nextName
  let invName = proof.invariantName
  let initDef = initName & "_" & scope & ".0." & suffix
  let nextDef = nextName & "_" & scope & ".0." & suffix
  let invDef = invName & "_" & scope & ".0." & suffix

  result.openTree("stmts", proof.source.function.info)
  result.openTree("variables", proof.source.function.info)
  for state in proof.source.states: result.addSymUse(state.id, state.name.info)
  result.closeTree()
  emitDefinition(result, initDef, proof.init, proof.source.function.info)
  emitDefinition(result, nextDef, proof.next, proof.source.specMark.info)
  emitDefinition(result, invDef, proof.invariant, proof.source.checkMark.info)
  for intermediate in proof.intermediate:
    emitDefinition(result, intermediate, proof.source.function.info)

  result.openTree("spec", proof.source.specMark.info)
  result.openTree("always-stutter", proof.source.specMark.info)
  result.addSymUse(initDef, proof.source.specMark.info)
  result.addSymUse(nextDef, proof.source.specMark.info)
  result.openTree("tuple", proof.source.specMark.info)
  for state in proof.source.states: result.addSymUse(state.id, state.name.info)
  result.closeTree()
  result.closeTree()
  result.closeTree()
  result.openTree("check", proof.source.checkMark.info)
  result.addSymUse(invDef, proof.source.checkMark.info)
  result.closeTree()
  result.closeTree()
