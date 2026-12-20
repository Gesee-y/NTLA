# NTLA

Nimony's TLA plugin for formal programs verification.
This is stil ongoing and kind of experimental so expect bugs here and there for now (it's getting actively fixed)

# Requirements

You need both nimony and tlanif in your path for this to works.
It's been tested on ubuntu and still need more works on for windows support

# Quick start

The API is kind of straightforward:

```nim
import ../src/ntla
toTLA()

proc X(x: var int) =
  if x == 49: x = 0
  else: x = x + 1

proc Y(y: var int) =
  if y == 49: y = 0
  else: y = y + 1

proc Z(z: var int) =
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
  {.tlaCheck: Inv(x, y, z).}
```

## Quick API explanation

- `toTLA` extract the proofs from the module
- `{.tlaInv.}`: mark the invariant to prove, there will soon be no need to use this again
- `{.tlaAction.}`: Used to define an action that can't be expressed in nim
- `{.tlaSpec.}`: Temporal spec of the proof
- `{.tlaCheck.}`: The condition to validate

## Benefits

- You can now have tla proofs along your regular code
- Proof fully uses value semantics to allow local reasoning, a function is the proof unit
- Proof runs in parallel, as independent functions are independent proofs

## Contribution

The project is open to all contributions if they are of quality. This projet will heavily be worked on so it can seamlessly integrate in your workflow beyond toy proofs

## License

This project is under the MIT license
