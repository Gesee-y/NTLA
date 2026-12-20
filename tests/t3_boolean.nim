import ../src/ntla
toTLA()

proc Toggle(open: var bool) {.tlaAction.} =
  if open: open = false
  else: open = true

proc AlwaysValid(open: bool): bool {.tlaInv.} = true

proc BooleanProof() =
  var open {.tlaInit, used.} = false
  {.tlaAction: Next => Toggle(open).}
  {.tlaSpec: Init and alwaysStutter(Next, (open,)).}
  {.tlaCheck: AlwaysValid.}
