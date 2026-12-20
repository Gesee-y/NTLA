import ../src/ntla
toTLA()

proc Advance(pc: var int) = pc = 1
proc InRange(pc: int): bool {.tlaInv.} = pc >= 0 and pc <= 1

proc LivenessExample() =
  var pc {.tlaInit, used.} = 0
  {.tlaAction: Next => Advance(pc).}
  {.tlaSpec: Init and eventually(Next, pc == 1).}
  {.tlaCheck: InRange(pc).}