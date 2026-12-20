import ../src/ntla
toTLA()

proc Advance(pc: var int) = pc = 1
proc Safe(pc: int): bool {.tlaInv.} = pc >= 0 and pc <= 1

proc LiveDeadlock() =
  var pc {.tlaInit, used.} = 0
  {.tlaAction: Next => Advance(pc).}
  # Deadlock freedom needs temporal checking beyond alwaysStutter.
  {.tlaSpec: Init and eventually(Next, pc == 1).}
  {.tlaCheck: Safe(pc).}
