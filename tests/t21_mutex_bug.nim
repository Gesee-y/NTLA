import ../src/ntla
toTLA()

proc Acquire(locked: var bool; owner: var int) =
  if not locked:
    locked = true
    owner = 1
  else:
    locked = locked

proc WrongRelease(locked: var bool; owner: var int) =
  if locked:
    owner = 2
  else:
    owner = owner

proc MutexInvariant(locked: bool; owner: int): bool {.tlaInv.} =
  not locked or owner == 1

proc MutexBug() =
  var locked {.tlaInit, used.} = false
  var owner {.tlaInit, used.} = 0
  {.tlaAction: Next => Acquire(locked, owner) or WrongRelease(locked, owner).}
  {.tlaSpec: Init and alwaysStutter(Next, (locked, owner)).}
  {.tlaCheck: MutexInvariant(locked, owner).}
