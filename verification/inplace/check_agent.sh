#!/bin/sh
# SPDX-FileCopyrightText: 2026 Steven Hé (Sīchàng) <stevensichanghe@gmail.com>
# SPDX-License-Identifier: AGPL-3.0-or-later
# Verifies crates/teamtype/src/agent_core.rs in place (the same file cargo compiles), then runs
# mutants that must each fail verification. Needs Verus (VERUS=...).
set -eu
V=${VERUS:-/hdd1/sichangheagent/vl_meeting_work/tools/verus-x86-linux/verus}
cd -- "$(dirname -- "$0")/../.."
F=crates/teamtype/src/agent_core.rs
res() { "$V" --crate-type=lib "$1" 2>&1 | grep 'verification results' || echo 'did not compile'; }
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
mut prefix_skips_mismatch 's/p < new.len() \&\& old\[p\] == new\[p\]/p < new.len()/'
mut suffix_may_overlap_prefix 's/while p + s < old.len() \&\& p + s < new.len()/while s < old.len() \&\& s < new.len()/'
mut second_match_resets_first "s/            if n == 0 {/            if n <= 1 {/"
mut overlapping_ops_accepted 's/if start < at || len/if len/'
mut edit_after_edit_sent '388s/if s.edit_sent {/if false {/'
mut close_ack_early '406s/if s.edit_sent {/if true {/'
mut barrier_twice 's/(Exchange { seen: s.seen, edit_sent: true }, Act::SendEdit)/(Exchange { seen: s.seen, edit_sent: false }, Act::SendEdit)/'
