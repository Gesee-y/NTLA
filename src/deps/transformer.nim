import plugins
import std/strutils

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

proc transform(module: NifCursor): NifBuilder =
  ## Module plugins replace the complete sem-checked module. Keep its typed
  ## declarations and executable code, removing NTLA's compile-time marks.
  result = createTree()
  var input = module
  copyWithoutNtlaPragmas(result, input)

saveTree transform(loadPluginInput())
