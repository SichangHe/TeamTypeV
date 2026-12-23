#!/bin/sh
# SPDX-FileCopyrightText: 2026 Steven Hé (Sīchàng) <stevensichanghe@gmail.com>
# SPDX-License-Identifier: AGPL-3.0-or-later
# Verifies crates/teamtype/src/pending_core.rs in place (the same file cargo compiles), then runs
# mutants that must each fail verification. Needs Verus (VERUS=...) and ~10 GiB free RAM.
set -eu
V=${VERUS:-/hdd1/sichangheagent/vl_meeting_work/tools/verus-x86-linux/verus}
cd -- "$(dirname -- "$0")/../.."
F=crates/teamtype/src/pending_core.rs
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
mut mark_overwrites_base 's/if self.list.contains_key(&key) {/if false \&\& self.list.contains_key(\&key) {/'
mut failed_save_counts_as_saved 's/self.unsaved = !ok;/self.unsaved = false;/'
mut save_document_while_unsaved 's/^        !self.unsaved$/        true/'
mut model_saves_document_while_unsaved 's/Op::SaveDocument => if s.unsaved { s }/Op::SaveDocument => if false { s }/'
mut hex_not_injective 's/out.push(nib_exec(b % 16));/out.push(nib_exec(b \/ 16));/'
mut kept_name_split_wrong 's/rest\[j\] != 45$/rest[j] != 47/'
mut records_void_ignores_unreadable_document 's/(document_loaded \&\& persist \&\& !init, persist \&\& (init || !document_loaded))/(persist \&\& !init, persist \&\& init)/'
