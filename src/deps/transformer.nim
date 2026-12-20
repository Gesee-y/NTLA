import plugins
import std/strutils
import ./errors

const NtlaPragmas = ["tlaAction", "tlaInit", "tlaSpec", "tlaInv", "tlaCheck", "tlaAssume"]

proc isNtlaPragma(n: NifCursor): bool =
  if n.kind != TagLit or not n.renderNode.startsWith("(pragma "):
    return false
  let name = firstChild(n)
  if name.kind notin {Symbol, SymbolDef}:
    return false
  let shortName = name.symText.split('.')[0]
  shortName in NtlaPragmas

proc copyWithoutNtlaPragmas(outTree: var NifBuilder; input: var NifCursor) =
  if not input.hasMore:
    return
  if input.isNtlaPragma:
    input.skip()
    return
  if input.kind != TagLit:
    outTree.takeTree(input)
    return

  outTree.copyInto(input):
    while input.hasMore:
      copyWithoutNtlaPragmas(outTree, input)

proc hasPragma(module: NifCursor; wanted: string): bool =
  result = false
  if module.isNtlaPragma:
    let pragmaName = firstChild(module).symText.split('.')[0]
    if pragmaName == wanted: return true
  if module.kind == TagLit:
    for child in module.children:
      if hasPragma(child, wanted): return true

proc transform(module: NifCursor): NifBuilder =
  ## Module plugins replace the complete sem-checked module. Keep its typed
  ## declarations and executable code, removing NTLA's compile-time marks.
  result = createTree()
  for required in ["tlaInit", "tlaAction", "tlaSpec", "tlaCheck"]:
    if not module.hasPragma(required):
      reportError(module.info, "NTLA module is missing a `" & required & "` annotation")
  var input = module
  copyWithoutNtlaPragmas(result, input)
  if hasErrors():
    flushErrors(result)

saveTree transform(loadPluginInput())
