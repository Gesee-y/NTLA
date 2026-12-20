import ../src/ntla
toTLA()

proc Acquire(locked: var bool; owner: var int) {.tlaAction.} =
  if not locked:
    locked = true
    owner = 1
  else:
    locked = locked

proc Release(locked: var bool; owner: var int) {.tlaAction.} =
  if locked and owner == 1:
    locked = false
    owner = 0
  else:
    locked = locked

proc MutexInvariant(locked: bool; owner: int): bool {.tlaInv.} =
  not locked or owner == 1

proc MutexProof() =
  var locked {.tlaInit, used.} = false
  var owner {.tlaInit, used.} = 0
  {.tlaAction: Next => Acquire(locked, owner) or Release(locked, owner).}
  {.tlaSpec: Init and alwaysStutter(Next, (locked, owner)).}
  {.tlaCheck: MutexInvariant.}
