import ../src/ntla
toTLA()

proc Acquire(count: var int) =
  if count < 2:
    count = count + 1
  else:
    count = count

proc Release(count: var int) =
  if count > 0:
    count = count - 1
  else:
    count = count

proc RefcountInvariant(count: int): bool {.tlaInv.} =
  count >= 0 and count <= 2

proc RefcountProof() =
  var count {.tlaInit, used.} = 0
  {.tlaAction: Next => Acquire(count) or Release(count).}
  {.tlaSpec: Init and alwaysStutter(Next, (count,)).}
  {.tlaCheck: RefcountInvariant(count).}