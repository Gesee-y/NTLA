import ../src/ntla
toTLA()

proc Advance(pc: var int) = pc = 1
proc Safe(pc: int): bool {.tlaInv.} = pc >= 0 and pc <= 1

proc LiveIntermittent() =
  var pc {.tlaInit, used.} = 0
  {.tlaAction: Next => Advance(pc).}
  # Intermittent progress is represented here by an unsupported temporal form.
  {.tlaSpec: Init and leadsTo(pc == 0, pc == 1).}
  {.tlaCheck: Safe(pc).}
