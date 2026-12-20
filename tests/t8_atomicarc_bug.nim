import ../src/ntla
toTLA()

proc Release(count: var int) = count = count - 1
proc Nonnegative(count: int): bool {.tlaInv.} = count >= 0

proc AtomicArcBug() =
  var count {.tlaInit, used.} = 0
  {.tlaAction: Next => Release(count).}
  {.tlaSpec: Init and alwaysStutter(Next, (count,)).}
  {.tlaCheck: Nonnegative(count).}