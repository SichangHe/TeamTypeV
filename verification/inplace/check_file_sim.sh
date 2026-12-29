#!/bin/sh
# SPDX-FileCopyrightText: 2026 Steven Hé (Sīchàng) <stevensichanghe@gmail.com>
# SPDX-License-Identifier: AGPL-3.0-or-later
# Breaks one rule of the saved files at a time in a copy of the last commit, and checks that the
# simulation (crates/teamtype/src/files_sim_tests.rs) notices. Needs a few minutes, and as much
# memory as a build. CARGO is the command to use; CARGO_TARGET_DIR should name a directory of its own.
set -eu
CARGO=${CARGO:-cargo}
cd -- "$(dirname -- "$0")/../.."
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
git archive HEAD | tar -x -C "$tmp"
src=$tmp/crates/teamtype/src
run() {
    (cd "$tmp" && $CARGO test --locked -p teamtypev --lib --no-default-features \
        --config profile.test.package.teamtypev.opt-level=1 -- files_sim >"$tmp/log" 2>&1)
}
run || { echo "BAD the simulation fails without a broken rule"; tail -30 "$tmp/log"; exit 1; }
bad=0
mut() { # name, file, sed expression
    cp "$src/$2" "$tmp/kept"
    sed -i "$3" "$src/$2"
    if cmp -s "$tmp/kept" "$src/$2"; then echo "BAD $1 did not change the file"; bad=1
    elif run; then echo "BAD $1: not noticed"; bad=1
    elif ! grep -q 'test result: FAILED' "$tmp/log"; then echo "BAD $1 does not compile"; bad=1
    else echo "ok $1: $(grep -A1 'panicked at' "$tmp/log" | sed -n 2p | cut -c1-100)"; fi
    cp "$tmp/kept" "$src/$2"
}
# the rules of the core
mut displaced_is_dropped file_core.rs 's/let merge = if same(&base, &displaced) {/let merge = if true {/'
mut exchange_not_noticed file_core.rs 's/Event::Stage(Look::File { id, bytes }) => if is(staged.id, id) {/Event::Stage(Look::File { id, bytes }) => if true {/'
mut exchange_assumed file_core.rs 's/Event::Stage(Look::File { id, bytes }) => if is(staged.id, id) {/Event::Stage(Look::File { id, bytes }) => if false {/'
mut new_file_not_noticed file_core.rs 's/Some(_) => exchanged(base, new, None, staged.name),/Some(_) => unchanged(State::Clean { base }),/'
mut outside_not_merged file_core.rs 's/merge: Some(Merge { base, outside }),/merge: None,/'
mut merged_twice file_core.rs 's/state: State::Clean { base: place },/state: State::Clean { base: copy(\&base) },/'
# the order: nothing happens before it is saved
mut exchange_without_save files.rs '/let mut directories/i let _ = ();
s/^        self\.save(doc)?;$/        let _ = self.save(doc);/'
mut drop_before_save files.rs 's/Act::Drop(name) => self.drops.push(name),/Act::Drop(name) => drop(sandbox::drop_staged(\&self.base_dir, name)),/'
# one save has all that belongs together
mut failed_save_forgotten files.rs 's/^            self\.store\.save(changes, files, applied)?;/            let saved = self.store.save(changes, files, applied); self.changes.clear(); saved?;/'
mut states_not_saved files.rs '/fn save(/,/^    }/s/\.changed_states$/.changed_states.iter().take(0).collect::<Vec<_>>()/'
mut applied_not_saved files.rs 's/^        self\.changed_sessions\.insert.*$//'
exit $bad
