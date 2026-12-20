# Nimony plugin proof cases

Run from WSL at the repository root:

```sh
nimony --ff --forcebuild -d:strictVerify c tests/t1.nim
```

Strict mode starts every proof and streams each tlanif result to the console.
The fixtures below exercise supported scalar safety checks and explicit errors
for the current unsupported language features.

| tlanif example family | Plugin case | Expected result |
| --- | --- | --- |
| `mutex.nif` | `t6_mutex.nim` | finite mutex safety proof passes |
| `mutex_bug.nif` | `t4_counterexample.nim` | tlanif counterexample is printed |
| `atomicarc.nif` | `t7_atomicarc.nim` | bounded reference count safety proof passes |
| `atomicarc_bug.nif` | `t8_atomicarc_bug.nim` | tlanif counterexample is printed |
| `atomicarc_cursor.nif` | `t11_atomicarc_cursor.nim` | cursor resurrection counterexample is printed |
| `live_*.nif` | `t9_liveness_unsupported.nim` | non-`alwaysStutter` spec is rejected |
| `yrc.nif` | `t10_yrc_unsupported.nim` | unsupported `case` action is rejected |

Additional cases:

- `t1.nim`: a proof with an intermediate helper function.
- `t2_parallel.nim`: two independently launched proofs.
- `t3_boolean.nim`: boolean state and action.
- `t_no_proof.nim`: a module without proofs passes through unchanged.

Expected-failure cases return a nonzero compiler status:

```sh
nimony --ff --forcebuild -d:strictVerify c tests/t4_counterexample.nim
nimony --ff --forcebuild -d:strictVerify c tests/t5_unsupported.nim
nimony --ff --forcebuild -d:strictVerify c tests/t8_atomicarc_bug.nim
nimony --ff --forcebuild -d:strictVerify c tests/t9_liveness_unsupported.nim
nimony --ff --forcebuild -d:strictVerify c tests/t10_yrc_unsupported.nim
nimony --ff --forcebuild -d:strictVerify c tests/t11_atomicarc_cursor.nim
```