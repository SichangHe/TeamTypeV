#!/bin/sh
# Verifies the proof and runs the negative controls (each must report errors).
V=${VERUS:-verus}
cd "$(dirname "$0")" || exit 1
avail=$(awk '/MemAvailable/ {print int($2/1048576)}' /proc/meminfo)
[ "$avail" -ge 60 ] || { echo "need >=60 GiB MemAvailable, have $avail"; exit 1; }
for f in daemon_proof.rs panic_proof.rs tp1_id.rs git_identity.rs trash_prune.rs git_queue.rs; do echo "== $f (expect: 0 errors)"; timeout 900 $V $f 2>&1 | grep "verification results"; done
for f in negative/*.rs; do
  echo "== $f (expect: errors)"
  timeout 300 $V "$f" 2>&1 | grep "verification results"
done
echo "== diff_proof.rs (expect: 4 verified, 0 errors; imports tp1_id.rs, --verify-root verifies only this file)"
timeout 600 $V diff_proof.rs --verify-root 2>&1 | grep "verification results"
echo "== panic_wired.rs (expect: 0 errors; negative/wired_*.rs must error)"
timeout 900 $V panic_wired.rs 2>&1 | grep "verification results"
echo "== check_ot_glue.sh (expect: len_link.rs 7 and ot_glue_link.rs 10 verified, 0 errors; eight mutants rejected; negative/len_link_tr_swapped.rs must error)"
VERUS=$V sh ./check_ot_glue.sh
