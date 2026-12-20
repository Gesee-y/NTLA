import ../src/ntla
toTLA()

proc Advance(pc: var int) = pc = 1
proc Safe(pc: int): bool {.tlaInv.} = pc >= 0 and pc <= 1

proc LiveStress() =
  var pc {.tlaInit, used.} = 0
  {.tlaAction: Next => Advance(pc).}
  # Stress liveness remains an explicit unsupported-form test.
  {.tlaSpec: Init and strongFairness(Next).}
  {.tlaCheck: Safe(pc).}
