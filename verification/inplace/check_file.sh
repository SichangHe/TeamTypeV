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
# what another program changed counts in the middle of a save
mut no_wait 's/^    if !quiet {$/    if false {/'
# the same for a file that is away for a moment, when a peer made one with its name
mut no_wait_to_create 's/base.is_none() \&\& !quiet/false/'
# an outside change becomes the base without being merged
mut outside_not_merged 's/merge: Some(Merge { base, outside }),/merge: None,/'
# an outside change is merged, and stays to be merged again
mut merged_twice 's/state: State::Clean { base: place },/state: State::Clean { base: copy(\&base) },/'
# a joiner's own file is merged into the shared one
mut join_merges 's/if first \&\& own \&\& !holds(&look, &shared) {/if false {/'
# a restart takes an exchanged file for one that was not
mut exchange_not_noticed 's/step_to(State::Clean { base: new }, Act::Watch { name, base });/step_to(State::Clean { base }, Act::Watch { name, base: new });/'
# a restart takes a file that was not exchanged for one that was
mut exchange_assumed 's/step_to(State::Clean { base }, Act::Watch { name, base: new });/step_to(State::Clean { base: new }, Act::Watch { name, base });/'
# a staged file that is missing counts as exchanged
mut absence_is_evidence 's/is(&place, staged.id) || holds(&stage, &base) \&\& base.is_some()/is(\&place, staged.id) || matches!(stage, Look::Nothing)/'
mut nothing_is_evidence 's/holds(&stage, &base) \&\& base.is_some()/holds(\&stage, \&base)/'
# a guess where nothing tells
mut guess_the_place 's/known_stage \&\& (holds(&place, &new) || holds(&place, &base))/known_stage/'
mut guess_the_staged 's/if known_stage \&\& (holds/if true \&\& (holds/'
# a late write is thrown away
mut late_write_dropped 's/File { .. } => if holds(&look, base) {/File { .. } => if true {/'
mut deleted_while_open 's/if may_go { Watched::Forget } else { Watched::Keep }$/Watched::Forget/'
# Broken order of actions: the rules that the glue must keep are needed.
drop_line() { mut "$1" "/^proof fn $2(/,/^{/{/$3/d}"; }
drop_line exchange_before_save exchange 'w.mem == w.saved,'
drop_line exchange_twice exchange '!w.exchanged.contains'
drop_line drop_before_save drop_loses_nothing 'names(w.saved, name'
