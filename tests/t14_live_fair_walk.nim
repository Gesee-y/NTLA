import ../src/ntla
toTLA()

proc Advance(pc: var int) = pc = 1
proc Safe(pc: int): bool {.tlaInv.} = pc >= 0 and pc <= 1

proc LiveFairWalk() =
  var pc {.tlaInit, used.} = 0
  {.tlaAction: Next => Advance(pc).}
  # Fairness operators are outside the current safety lowering.
  {.tlaSpec: Init and weakFairness(Next).}
  {.tlaCheck: Safe(pc).}
