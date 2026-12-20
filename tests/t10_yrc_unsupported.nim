import ../src/ntla
toTLA()

proc Collecting(state: var int) =
  case state
  of 0: state = 1
  of 1: state = 2
  else: state = 0

proc InRange(state: int): bool {.tlaInv.} = state >= 0 and state < 3

proc YrcExample() =
  var state {.tlaInit, used.} = 0
  {.tlaAction: Next => Collecting(state).}
  {.tlaSpec: Init and alwaysStutter(Next, (state,)).}
  {.tlaCheck: InRange(state).}