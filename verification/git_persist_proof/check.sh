#!/bin/sh
# Runs each negative control of crash/ and pending/ and checks it fails (some error), so the
# positive proofs are not vacuous. The positive proofs run from correspondence/verus_targets.txt.
V=${VERUS:-/hdd1/sichangheagent/vl_meeting_work/tools/verus-x86-linux/verus}
cd "$(dirname "$0")" || exit 1
MEM=$(awk '/MemAvailable/{print int($2/1048576)}' /proc/meminfo)
[ "$MEM" -ge "${MIN_GB:-4}" ] || { echo "need >=${MIN_GB:-4} GiB MemAvailable, have $MEM"; exit 2; }
st=0
for f in crash/negative/mark_never_records.rs pending/negative/multi_mark_overwrites.rs \
         pending/negative/multi_copy_only_batch.rs \
         sandbox_fd/negative/no_pin.rs sandbox_fd/negative/follows_symlink.rs; do
  res=$(cd "$(dirname "$f")" && timeout 600 $V "$(basename "$f")" 2>&1 | grep "verification results")
  if echo "$res" | grep -q " 0 errors" || [ -z "$res" ]; then echo "BAD  $f: $res"; st=1
  else echo "ok   $f fails: $res"; fi
done
exit $st
