# NTLA Design

NTLA is a frontend implementation for Araq's `tlanif`.
This documents explains the design decisions I made in order to make this possible.

First of all I went full value semantics for a bunch of reason: Local reasoning, Token Matching, parallel proofs, safer optimization and so on.
References semantics would induce a global complexity that would only makes proofs harder to prove and to parallelize while even making the code slower (because of ref counting and aliasing). So let just throw that in the recycle bin.

Next Proof are built as function, let's take this snippet:

```nim
proc X(x: var int) =
  x = (x + 1) mod 50

proc Y(y: var int) =
  y = (y + 1) mod 50

proc Z(z: var int) =
  z = (z + 1) mod 40

proc Inv(x, y, z: int): bool {.tlaInv.} =
  (x >= 0 and x < 50) and
  (y >= 0 and y < 50) and
  (z >= 0 and z < 40)

proc main() =
  var x {.tlaInit.} = 0
  var y {.tlaInit.} = 0
  var z {.tlaInit.} = 0

  {.tlaAction: Next => X(x) or Y(y) or Z(z).}
  {.tlaSpec: Init and alwaysStutter(Next, (x, y, z)).}
  {.tlaCheck: Inv(x, y, z).}
```

A `tlaAction` is a step that can change the state of a variable, since those state changes may not always be expressible in Nimony, we can directly define it in the pragma without aannotating a function, ntla can just fetch declarations when it sees them used. This way proofs directly grows with your project and stays in sync without getting wrong result because some unannotated proc had some untracked side effects. Function that are not available in the current module fail unless they are assumed to have noAction (`{.tlaAssume: someUnknownFunction(args) => NO_ACTION.}`) which deletes it from the proof. The other ones will be included in the proofs that uses them as intermediate steps

`tlaInit` define a variable and it's initial state, since a proof is local to a function, we can easily reason about the variable and make an accurate transformation to tlanif

`tlaSpec` is just the temporal expression of the proof
`tlaCheck` is what should be proved.

There is a last one, `tlaAssume` which is a direct translation between an expression to another, like `{.tlaAssume: tryAcquire(lock) => (not locked and prime(locked) = true) or (locked and prime(locked) = locked).}`, this is local to a proof (function)

That's pretty much it.
The remaining should be infered from nim. Since we used value semantics, unchanged variables are trivial to find, they are just non var param, but there is this `unchanged(...)`
Operations unsupported on tlanif will just be refused (an `assume` can always be used)

The proofs are parallel since they are independent functions so even 5 of them can run at the same times without interfering with each other and it doesn't stop compilation, your program continue compiling while the proofs run in the background (unless you use `-d:strictVerify`)! 
