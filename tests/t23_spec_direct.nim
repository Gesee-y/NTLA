import ../src/ntla
toTLA()

proc Advance(x: var int) =
  if x == 1: x = 0
  else: x = x + 1

proc InRange(x: int): bool {.tlaInv.} = x >= 0 and x <= 1

proc DirectSpecProof() =
  var x {.tlaInit, used.} = 0
  # The transition call can live directly in tlaSpec; tlaAction is optional.
  {.tlaSpec: Init and Advance(x).}
  {.tlaCheck: InRange(x).}