import ../src/ntla
toTLA()

proc Advance(pc: var int) = pc = 1
proc Safe(pc: int): bool {.tlaInv.} = pc >= 0 and pc <= 1

proc LivePendingWorker() =
  var pc {.tlaInit, used.} = 0
  {.tlaAction: Next => Advance(pc).}
  # Pending-worker progress requires an eventuality check.
  {.tlaSpec: Init and eventually(Next, pc == 1).}
  {.tlaCheck: Safe(pc).}
