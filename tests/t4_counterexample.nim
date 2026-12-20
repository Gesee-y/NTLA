import ../src/ntla
toTLA()

proc Increment(x: var int) {.tlaAction.} =
  x = x + 1

proc TooSmall(x: int): bool {.tlaInv.} = x < 2

proc CounterexampleProof() =
  var x {.tlaInit, used.} = 0
  {.tlaAction: Next => Increment(x).}
  {.tlaSpec: Init and alwaysStutter(Next, (x,)).}
  {.tlaCheck: TooSmall.}
