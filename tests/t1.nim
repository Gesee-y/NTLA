import ../src/ntla
toTLA()

proc X(x: var int) {.tlaAction.} =
  x = (x + 1) mod 50

proc Y(y: var int) {.tlaAction.} =
  y = (y + 1) mod 50

proc Z(z: var int) {.tlaAction.} =
  z = (z + 1) mod 40

proc Inv(x, y, z: int): bool {.tlaInv.} =
  (x >= 0 and x < 50) and
  (y >= 0 and y < 50) and
  (z >= 0 and z < 40)

proc main() =
  var x {.tlaInit, used.} = 0
  var y {.tlaInit, used.} = 0
  var z {.tlaInit, used.} = 0

  {.tlaAction: Next => X(x) or Y(y) or Z(z).}
  {.tlaSpec: Init and alwaysStutter(Next, (x, y, z)).}
  {.tlaCheck: Inv.}
