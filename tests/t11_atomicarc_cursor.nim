import ../src/ntla
toTLA()

proc DropOwner(ownerDead: var bool; pending: var int) =
  ownerDead = true
  pending = 0

proc ResurrectFromCursor(ownerDead: var bool; pending: var int) =
  if ownerDead:
    pending = 1
  else:
    pending = pending

proc NoResurrection(ownerDead: bool; pending: int): bool {.tlaInv.} =
  not ownerDead or pending == 0

proc AtomicArcCursorBug() =
  var ownerDead {.tlaInit, used.} = false
  var pending {.tlaInit, used.} = 1
  {.tlaAction: Next => DropOwner(ownerDead, pending) or ResurrectFromCursor(ownerDead, pending).}
  {.tlaSpec: Init and alwaysStutter(Next, (ownerDead, pending)).}
  {.tlaCheck: NoResurrection(ownerDead, pending).}