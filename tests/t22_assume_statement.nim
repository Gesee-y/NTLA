import ../src/ntla
toTLA()

proc Step(x: var int) =
  # The marker tells the plugin to use this relation for the next source step.
  {.tlaAssume: unchanged(x).}
  x = x mod 100

proc UnknownStep(x: int) = discard
proc Nonnegative(x: int): bool {.tlaInv.} = x >= 0

proc AssumedProof() =
  var x {.tlaInit, used.} = 0
  {.tlaAssume: UnknownStep(x) => NO_ACTION.}
  {.tlaSpec: Init and (Step(x) or UnknownStep(x)).}
  {.tlaCheck: Nonnegative(x).}