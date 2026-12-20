import ../src/ntla
toTLA()

proc X(x: var int) {.tlaAction.} =
  if x == 49: x = 0
  else: x = x + 1

proc Y(y: var int) {.tlaAction.} =
  if y == 49: y = 0
  else: y = y + 1

proc Z(z: var int) {.tlaAction.} =
  if z == 39: z = 0
  else: z = z + 1

func nonnegative(x: int): bool = x >= 0

proc Inv(x, y, z: int): bool {.tlaInv.} =
  (nonnegative(x) and x < 50) and
  (y >= 0 and y < 50) and
  (z >= 0 and z < 40)

proc main() =
  var x {.tlaInit, used.} = 0
  var y {.tlaInit, used.} = 0
  var z {.tlaInit, used.} = 0

  {.tlaAction: Next => X(x) or Y(y) or Z(z).}
  {.tlaSpec: Init and alwaysStutter(Next, (x, y, z)).}
  {.tlaCheck: Inv.}
