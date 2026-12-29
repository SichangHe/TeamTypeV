#!/bin/sh
# SPDX-FileCopyrightText: 2026 Steven Hé (Sīchàng) <stevensichanghe@gmail.com>
# SPDX-License-Identifier: AGPL-3.0-or-later
# Verifies crates/teamtype/src/ot_core.rs in place (the same file cargo compiles), then runs
# mutants that must each fail verification. Needs Verus (VERUS=...) and ~10 GiB free RAM.
set -eu
V=${VERUS:-verus}
cd -- "$(dirname -- "$0")/../.."
F=crates/teamtype/src/ot_core.rs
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
mut skip_editor_revision_bump 's/self.editor_revision += 1;/self.editor_revision += 0;/'
mut never_confirm 's/let seen = self.editor_queue.len() - (self.daemon_revision - rev);/let seen: usize = 0;/'
mut accept_future_rev 's/if rev > self.daemon_revision {/if rev > self.daemon_revision + 1 {/'
mut skip_transform 's/self.current_content = O::apply(\&self.current_content, \&their);/self.current_content = O::apply(\&self.current_content, o);/'
mut mutate_before_validate 's/let base = match self.editor_base(rev) {/self.editor_revision = 0; let base = match self.editor_base(rev) {/'
mut crdt_not_queued 's/self.editor_queue.push(o);/let _ = o;/'
mut bases_off_by_one 's/r.push(copy_string(\&d));/r.push(O::apply(\&d, \&self.editor_queue[i]));/'
mut crdt_skips_fit_check 's/if !O::fits_in(\&self.current_content, \&o) {/if false {/'
mut edit_skips_fit_check 's/if !O::fits_in(\&base, o) {/if false {/'
mut stale_reported_as_future 's/return Err(Reject::Stale);/return Err(Reject::Future);/'
mut join_counts_all_ops 's/self.daemon_revision = self.daemon_revision - self.editor_queue.len() + 1;/self.daemon_revision = self.daemon_revision;/'
mut join_to_another_text 's/if !is_same_text(\&text, \&self.current_content) {/if false {/'
