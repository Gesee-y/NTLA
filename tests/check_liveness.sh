#!/usr/bin/env bash
set -u

cases=(
  t12_live_deadlock t13_live_deep t14_live_fair_walk t15_live_groups
  t16_live_intermittent t17_live_no_fair t18_live_pending_worker
  t19_live_progress t20_live_stress
)
failed=0
for test_name in "${cases[@]}"; do
  log_file="/tmp/ntla-${test_name}.log"
  if nimony --ff --forcebuild -d:strictVerify c "tests/${test_name}.nim" >"${log_file}" 2>&1; then
    echo "FAIL ${test_name}: unsupported liveness unexpectedly compiled"
    failed=1
  elif grep -Eq 'temporal operator|cannot resolve|tlaSpec must use exactly' "${log_file}"; then
    echo "PASS ${test_name}: rejected unsupported liveness spec"
  else
    echo "FAIL ${test_name}: unexpected compiler diagnostic"
    cat "${log_file}"
    failed=1
  fi
done
exit "${failed}"