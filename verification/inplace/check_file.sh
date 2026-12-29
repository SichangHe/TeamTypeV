#!/bin/sh
# SPDX-FileCopyrightText: 2026 Steven Hé (Sīchàng) <stevensichanghe@gmail.com>
# SPDX-License-Identifier: AGPL-3.0-or-later
# Verifies crates/teamtype/src/file_core.rs in place (the same file cargo compiles), then runs
# mutants that must each fail verification. Needs Verus (VERUS=...); about 1 GiB of memory.
set -eu
V=${VERUS:-verus}
cd -- "$(dirname -- "$0")/../.."
F=crates/teamtype/src/file_core.rs
res() { "$V" --crate-type=lib "$1" 2>&1 | grep 'verification results'; }
echo "== $F"; out=$(res "$F"); echo "$out"
echo "$out" | grep -q ' 0 errors' || exit 1
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
mut() { # name, sed expression
    sed "$2" "$F" > "$tmp/m.rs"
    cmp -s "$F" "$tmp/m.rs" && { echo "BAD mutant $1 did not change the file"; exit 1; }
    out=$(res "$tmp/m.rs" || true)
    # No result line: the mutant does not compile, which proves nothing.
    [ -n "$out" ] || { echo "BAD mutant $1 does not compile"; exit 1; }
    echo "$out" | grep -q ' 0 errors' && { echo "BAD mutant $1 verified"; exit 1; }
    echo "ok mutant $1 rejected: $out"
}
# Broken code.
# what another program wrote right before the exchange is thrown away
mut displaced_is_dropped 's/let merge = if same(&base, &displaced) {/let merge = if true {/'
# a restart takes an exchanged file for one that was not
mut exchange_not_noticed 's/Event::Stage(Look::File { id, bytes }) => if is(staged.id, id) {/Event::Stage(Look::File { id, bytes }) => if true {/'
# a restart takes a file that was not exchanged for one that was
mut exchange_assumed 's/Event::Stage(Look::File { id, bytes }) => if is(staged.id, id) {/Event::Stage(Look::File { id, bytes }) => if false {/'
# the same, after a new file was moved to its place
mut new_file_not_noticed 's/Some(_) => exchanged(base, new, None, staged.name),/Some(_) => unchanged(State::Clean { base }),/'
# a look that failed is taken for a missing file
mut unknown_is_nothing 's/Event::Stage(Look::Nothing) => match/Event::Stage(Look::Nothing | Look::Unknown) => match/'
# an outside change becomes the base without being merged
mut outside_not_merged 's/merge: Some(Merge { base, outside }),/merge: None,/'
# an outside change is merged, and stays to be merged again
mut merged_twice 's/state: State::Clean { base: place },/state: State::Clean { base: copy(\&base) },/'
# an unreadable file after the exchange leaves the old base
mut strange_keeps_base 's/{ base } else { new } },/{ new } else { base } },/'
# a joiner's own file is merged into the shared one
mut join_merges 's/if first \&\& own \&\& !same(&place, &shared) {/if false {/'
# Broken order of actions: the rules that the glue must keep are needed.
drop_line() { mut "$1" "/^proof fn $2/,/^{/{/$3/d}"; }
drop_line exchange_before_save exchange 'w.mem == w.saved,'
drop_line exchange_twice exchange '!was_exchanged('
drop_line drop_before_save drop_loses_nothing 'w.saved.state, name'
drop_line drop_what_is_needed drop_loses_nothing 'w.mem.state, name'
