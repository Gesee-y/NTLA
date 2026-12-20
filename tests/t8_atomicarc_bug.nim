import ../src/ntla
toTLA()

proc Release(pending: var int; frees: var int) =
  if pending > 0:
    pending = pending - 1
    frees = frees # The stale decision loses the final release.
  else:
    pending = pending

proc NoLeak(pending: int; frees: int): bool {.tlaInv.} =
  pending > 0 or frees == 1

proc AtomicArcBug() =
  var pending {.tlaInit, used.} = 1
  var frees {.tlaInit, used.} = 0
  {.tlaAction: Next => Release(pending, frees).}
  {.tlaSpec: Init and alwaysStutter(Next, (pending, frees)).}
  {.tlaCheck: NoLeak(pending, frees).}
