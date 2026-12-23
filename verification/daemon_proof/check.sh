#!/bin/sh
# Verifies the proof and runs the negative controls (each must report errors).
V=${VERUS:-verus}
cd "$(dirname "$0")" || exit 1
avail=$(awk '/MemAvailable/ {print int($2/1048576)}' /proc/meminfo)
[ "$avail" -ge 60 ] || { echo "need >=60 GiB MemAvailable, have $avail"; exit 1; }
for f in daemon_proof.rs disk_proof.rs disk_full.rs panic_proof.rs tp1_id.rs git_identity.rs trash_prune.rs git_queue.rs; do echo "== $f (expect: 0 errors)"; timeout 900 $V $f 2>&1 | grep "verification results"; done
for f in negative/*.rs; do
  echo "== $f (expect: errors)"
  timeout 300 $V "$f" 2>&1 | grep "verification results"
done
echo "== diff_proof.rs (expect: 4 verified, 0 errors; imports tp1_id.rs, --verify-root verifies only this file)"
timeout 600 $V diff_proof.rs --verify-root 2>&1 | grep "verification results"
echo "== panic_wired.rs (expect: 79 verified, 0 errors; negative/wired_*.rs must error)"
timeout 900 $V panic_wired.rs 2>&1 | grep "verification results"
echo "== persist_order.rs (expect: 5 verified, 0 errors; its negative must error)"
timeout 300 $V persist_order.rs 2>&1 | grep "verification results"
echo "== pending_copy.rs (expect: 4 verified, 0 errors; its two negatives must error, each with a verified counterexample)"
timeout 300 $V pending_copy.rs 2>&1 | grep "verification results"
echo "== len_link.rs (expect: 3 verified, 0 errors; imports tp1_id.rs; negative/len_link_tr_swapped.rs must error)"
timeout 900 $V len_link.rs --verify-root 2>&1 | grep "verification results"
echo "== check_ot_glue.sh (expect: 7 verified, 0 errors; five mutants rejected)"
VERUS=$V sh ./check_ot_glue.sh
