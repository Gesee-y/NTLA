import ../src/ntla
toTLA()

proc Walk(x: var int) {.tlaAction.} =
  while x < 3:
    x = x + 1

proc Valid(x: int): bool {.tlaInv.} = x >= 0

proc UnsupportedProof() =
  var x {.tlaInit, used.} = 0
  {.tlaAction: Next => Walk(x).}
  {.tlaSpec: Init and alwaysStutter(Next, (x,)).}
  {.tlaCheck: Valid.}
