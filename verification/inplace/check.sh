#!/bin/sh
# SPDX-FileCopyrightText: 2026 Steven Hé (Sīchàng) <stevensichanghe@gmail.com>
# SPDX-License-Identifier: AGPL-3.0-or-later
# Verifies crates/teamtype/src/position_core.rs in place (the same file cargo compiles), then runs
# three mutants that must each fail verification. Needs Verus (VERUS=...) and ~10 GiB free RAM.
set -eu
V=${VERUS:-/hdd1/sichangheagent/vl_meeting_work/tools/verus-x86-linux/verus}
cd -- "$(dirname -- "$0")/../.."
F=crates/teamtype/src/position_core.rs
res() { "$V" --crate-type=lib "$1" 2>&1 | grep 'verification results'; }
echo "== $F"; out=$(res "$F"); echo "$out"
echo "$out" | grep -q ' 0 errors' || exit 1
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
mut() { # name, sed expression
    sed "$2" "$F" > "$tmp/m.rs"
    cmp -s "$F" "$tmp/m.rs" && { echo "BAD mutant $1 did not change the file"; exit 1; }
    out=$(res "$tmp/m.rs" || true)
    echo "$out" | grep -q ' 0 errors' && { echo "BAD mutant $1 verified"; exit 1; }
    echo "ok mutant $1 rejected: $out"
}
mut no_newline_exclusion 's/starts\[line + 1\] - starts\[line\] - 1/starts[line + 1] - starts[line]/'
mut scan_stops_early 's/starts\[l + 1\] <= off$/starts[l + 1] < off/'
mut line_off_by_one 's/if line >= starts.len() {/if line > starts.len() {/'
