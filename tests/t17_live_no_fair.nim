import ../src/ntla
toTLA()

proc Advance(pc: var int) = pc = 1
proc Safe(pc: int): bool {.tlaInv.} = pc >= 0 and pc <= 1

proc LiveNoFair() =
  var pc {.tlaInit, used.} = 0
  {.tlaAction: Next => Advance(pc).}
  # Liveness without fairness is still outside the current spec grammar.
  {.tlaSpec: Init and eventually(Next, pc == 1).}
  {.tlaCheck: Safe(pc).}
