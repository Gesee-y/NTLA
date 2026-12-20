import ../src/ntla
toTLA()

proc Toggle(open: var bool) = open = not open
proc AlwaysValid(open: bool): bool {.tlaInv.} = true

proc BooleanProof() =
  var open {.tlaInit, used.} = false
  {.tlaAction: Next => Toggle(open).}
  {.tlaSpec: Init and alwaysStutter(Next, (open,)).}
  {.tlaCheck: AlwaysValid(open).}