#!/bin/sh
# SPDX-FileCopyrightText: 2026 Steven Hé (Sīchàng) <stevensichanghe@gmail.com>
# SPDX-License-Identifier: AGPL-3.0-or-later
# Verifies crates/teamtype/src/disk_core.rs in place (the same file cargo compiles), then runs
# mutants that must each fail verification. Needs Verus (VERUS=...) and ~10 GiB free RAM.
set -eu
V=${VERUS:-/hdd1/sichangheagent/vl_meeting_work/tools/verus-x86-linux/verus}
cd -- "$(dirname -- "$0")/../.."
F=crates/teamtype/src/disk_core.rs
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
# restart overwrites an outside edit of a file peers deleted
mut recovery_ignores_base 's/(Some(_), None) => if same_opt(disk, base) {/(Some(_), None) => if true {/'
# an unseen non-empty displaced file is dropped (the bug `displaced_action` once had)
mut displaced_drops_unseen 's/None => if displaced.len() == 0 {/None => if true {/'
# a removal deletes outside bytes
mut removal_ignores_record 's/Some(b) => if same(b, removed) {/Some(b) => if true {/'
# a new file replaces the shared text a peer made
mut new_file_replaces_shared 's/(None, Some(s)) if started \&\& s.len() > 0/(None, Some(s)) if false/'
# byte comparison stops early
mut same_stops_early 's/while i < a.len()/while i + 1 < a.len()/'
