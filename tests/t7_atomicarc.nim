import ../src/ntla
toTLA()

proc Acquire(count: var int; alive: var bool) {.tlaAction.} =
  if alive:
    count = count + 1
  else:
    count = 1
    alive = true

proc Release(count: var int; alive: var bool) {.tlaAction.} =
  if count > 1:
    count = count - 1
  else:
    count = 0
    alive = false

proc RefcountInvariant(count: int; alive: bool): bool {.tlaInv.} =
  count >= 0 and (alive or count == 0)

proc RefcountProof() =
  var count {.tlaInit, used.} = 0
  var alive {.tlaInit, used.} = false
  {.tlaAction: Next => Acquire(count, alive) or Release(count, alive).}
  {.tlaSpec: Init and alwaysStutter(Next, (count, alive)).}
  {.tlaCheck: RefcountInvariant.}
