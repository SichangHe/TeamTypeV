#!/bin/sh
# Runs each negative control of sandbox_fd/ and checks it fails (some error), so the
# positive proofs are not vacuous. The positive proofs run from correspondence/verus_targets.txt.
V=${VERUS:-verus}
cd "$(dirname "$0")" || exit 1
MEM=$(awk '/MemAvailable/{print int($2/1048576)}' /proc/meminfo)
[ "$MEM" -ge "${MIN_GB:-4}" ] || { echo "need >=${MIN_GB:-4} GiB MemAvailable, have $MEM"; exit 2; }
st=0
for f in sandbox_fd/negative/no_pin.rs sandbox_fd/negative/follows_symlink.rs; do
  res=$(cd "$(dirname "$f")" && timeout 600 $V "$(basename "$f")" 2>&1 | grep "verification results")
  if echo "$res" | grep -q " 0 errors" || [ -z "$res" ]; then echo "BAD  $f: $res"; st=1
  else echo "ok   $f fails: $res"; fi
done
exit $st
