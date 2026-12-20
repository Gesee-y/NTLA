import ../src/ntla
toTLA()

proc Step(x: var int) = x = x mod 2
proc InRange(x: int): bool {.tlaInv.} = x >= 0 and x <= 1

proc AssumedExpressionProof() =
  var x {.tlaInit, used.} = 0
  # Rewrite an unsupported expression in a referenced action's body.
  {.tlaAssume: x mod 2 => x.}
  {.tlaSpec: Init and Step(x).}
  {.tlaCheck: InRange(x).}