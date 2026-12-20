import ../src/ntla
toTLA()

proc Advance(pc: var int) = pc = 1
proc Safe(pc: int): bool {.tlaInv.} = pc >= 0 and pc <= 1

proc LiveDeep() =
  var pc {.tlaInit, used.} = 0
  {.tlaAction: Next => Advance(pc).}
  # Nested liveness is a deliberate unsupported-input diagnostic case.
  {.tlaSpec: Init and always(eventually(Next, pc == 1)).}
  {.tlaCheck: Safe(pc).}
