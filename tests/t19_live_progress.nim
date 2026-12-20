import ../src/ntla
toTLA()

proc Advance(pc: var int) = pc = 1
proc Safe(pc: int): bool {.tlaInv.} = pc >= 0 and pc <= 1

proc LiveProgress() =
  var pc {.tlaInit, used.} = 0
  {.tlaAction: Next => Advance(pc).}
  # Progress is a liveness property and must be rejected with its source.
  {.tlaSpec: Init and always(eventually(pc == 1)).}
  {.tlaCheck: Safe(pc).}
