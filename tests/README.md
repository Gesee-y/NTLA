# Nimony plugin proof cases

Run from WSL at the repository root:

```sh
nimony -d:strictVerify c tests/t1.nim
```

Strict mode starts each proof and streams tlanif's output to the console. The
safety examples below are compact scalar adaptations. Liveness fixtures are
negative compatibility cases: they confirm that temporal forms outside the
current `alwaysStutter` lowering fail with a source snippet; they do not claim
to port the full upstream state spaces yet.

| tlanif example | Plugin case | Expected result |
| --- | --- | --- |
| `mutex.nif` | `t6_mutex.nim` | finite safety proof passes |
| `mutex_bug.nif` | `t21_mutex_bug.nim` | lock-owner counterexample printed |
| `atomicarc.nif` | `t7_atomicarc.nim` | bounded reference-count proof passes |
| `atomicarc_bug.nif` | `t8_atomicarc_bug.nim` | lost-final-release counterexample printed |
| `atomicarc_cursor.nif` | `t11_atomicarc_cursor.nim` | cursor-resurrection counterexample printed |
| `live_deadlock.nif` | `t12_live_deadlock.nim` | liveness form rejected |
| `live_deep.nif` | `t13_live_deep.nim` | nested liveness form rejected |
| `live_fair_walk.nif` | `t14_live_fair_walk.nim` | fairness form rejected |
| `live_groups.nif` | `t15_live_groups.nim` | fairness form rejected |
| `live_intermittent.nif` | `t16_live_intermittent.nim` | leads-to form rejected |
| `live_no_fair.nif` | `t17_live_no_fair.nim` | liveness form rejected |
| `live_pending_worker.nif` | `t18_live_pending_worker.nim` | liveness form rejected |
| `live_progress.nif` | `t19_live_progress.nim` | nested liveness form rejected |
| `live_stress.nif` | `t20_live_stress.nim` | fairness form rejected |
| `yrc.nif` | `t10_yrc_unsupported.nim` | unsupported `case` action rejected |

Additional plugin cases:

- `t1.nim`: helper lowering and explicit `tlaCheck: Inv(x, y, z)` arguments.
- `t2_parallel.nim`: two independently launched proofs.
- `t3_boolean.nim`: boolean state and action.
- `t4_counterexample.nim`: a small generic invariant counterexample.
- `t5_unsupported.nim`: unsupported `while` action with a snippet.
- `t22_assume_statement.nim`: `unchanged(x)` assumption, ignored modulo body and `NO_ACTION` call.
- `t23_spec_direct.nim`: direct `tlaSpec: Init and Advance(x)` without `tlaAction`.
- `t24_assume_expression.nim`: structural replacement of an unsupported modulo expression.
- `t_no_proof.nim`: module without proofs passes through.

Nimony rejects the brace-colon custom-pragma block form before plugins run.
The `tlaAssume` test uses an accepted standalone marker immediately before
the statement it replaces, which exercises the same lowering rule.

Run all nine liveness rejection fixtures with `bash tests/check_liveness.sh`
from WSL.