import ../src/ntla
toTLA()

proc Flip(x: var int) {.tlaAction.} =
  if x == 1: x = 0
  else: x = x + 1

proc InRangeX(x: int): bool {.tlaInv.} =
  x >= 0 and x < 2

proc InRangeY(y: int): bool {.tlaInv.} =
  y >= 0 and y < 2

proc FirstProof() =
  var x {.tlaInit, used.} = 0
  {.tlaAction: Next => Flip(x).}
  {.tlaSpec: Init and alwaysStutter(Next, (x,)).}
  {.tlaCheck: InRangeX.}

proc SecondProof() =
  var y {.tlaInit, used.} = 1
  {.tlaAction: Next => Flip(y).}
  {.tlaSpec: Init and alwaysStutter(Next, (y,)).}
  {.tlaCheck: InRangeY.}
