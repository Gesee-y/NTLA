

template toTLA*() =
  {.plugin: "deps/transformer".}
  when defined(strictVerify):
    {.tlaStrictVerify.}
template tlaStrictVerify*() {.pragma.}
template tlaAction*() {.pragma, untyped.}
template tlaInit*() {.pragma.}
template tlaSpec*() {.pragma.}
template tlaInv*() {.pragma.}
template tlaCheck*() {.pragma.}
template tlaAssume*() {.pragma, untyped.}
