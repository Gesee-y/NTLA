import plugins
import std/[syncio]

proc noTransform(n: var NifCursor): NifBuilder =
  result = createTree()
  echo n.renderNode
  result.takeTree(n)

var inp = loadPluginInput()
var c = inp
saveTree noTransform(c)