#!/bin/sh
# Verifies the proof, then runs each negative control and checks it fails on the INTENDED obligation
# (file:line:col of the first error), not merely somewhere.
V=${VERUS:-/hdd1/sichangheagent/vl_meeting_work/tools/verus-x86-linux/verus}
cd "$(dirname "$0")" || exit 1
MEM=$(awk '/MemAvailable/{print int($2/1048576)}' /proc/meminfo)
[ "$MEM" -ge "${MIN_GB:-4}" ] || { echo "need >=${MIN_GB:-4} GiB MemAvailable, have $MEM"; exit 2; }
st=0
echo "== boundary.rs (expect: 0 errors)"
out=$(timeout 900 $V boundary.rs 2>&1)
echo "$out" | grep "verification results"
echo "$out" | grep -q " 0 errors" || st=1
echo "== git_finish.rs: one path through any messages/git writes and finish_git (expect: 0 errors)"
out=$(timeout 900 $V git_finish.rs 2>&1); echo "$out" | grep "verification results"
echo "$out" | grep -q " 0 errors" || st=1
echo "== link_proof.rs = ../automerge_proof/patch_fidelity.rs + boundary.rs + link_bridge.rs.txt (expect: 0 errors)"
./make_link.sh
out=$(timeout 900 $V link_proof.rs --num-threads 2 2>&1); echo "$out" | grep "verification results"
echo "$out" | grep -q " 0 errors" || st=1
# control : expected error position : what it checks
while read -r f pos why; do
  out=$(timeout 300 $V "negative/$f" 2>&1)
  res=$(echo "$out" | grep "verification results")
  if echo "$out" | grep -q -- "--> negative/$f:$pos" && echo "$res" | grep -q " 1 errors"; then
    echo "ok   $f fails at $pos ($why)"
  else
    echo "BAD  $f: expected exactly 1 error at $pos ($why); got: $res"
    echo "$out" | grep -A1 "^error" | head -4
    st=1
  fi
done <<'LIST'
n1_keep_old_deltas.rs 359:44 inv_buf preserved by dstep
n2_no_revive.rs 359:73 inv_m preserved by dstep
n3_no_disk_remove.rs 359:100 inv_disk preserved by dstep
n4_delete_keeps_cache.rs 118:39 rel_at preserved by cache_step
n5_bytes_keep_ownership.rs 359:44 inv_buf preserved by dstep
n6_no_final_write.rs 327:13 fin_get postcondition
n15_git_new_file_dropped.rs 111:12 a file created by a peer during git must survive the rescan
n16_git_removal_not_deferred.rs 88:21 removals during git must be deferred
n17_link_no_shape.rs 1390:9 the link needs the shape condition
LIST
exit $st
