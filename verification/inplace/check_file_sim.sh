#!/bin/sh
# SPDX-FileCopyrightText: 2026 Steven Hé (Sīchàng) <stevensichanghe@gmail.com>
# SPDX-License-Identifier: AGPL-3.0-or-later
# Breaks one rule of the saved files at a time in a copy of the last commit, and checks that the
# simulation (crates/teamtype/src/files_sim_tests.rs) or the tests of `files.rs` notice. Needs a few minutes, as much
# memory as a build and 2 GB of disk, all of it removed at the end. CARGO is the command to use.
set -eu
CARGO=${CARGO:-cargo}
cd -- "$(dirname -- "$0")/../.."
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT; trap 'exit 1' HUP INT TERM
# All that Cargo makes, also where its settings name another folder: each run is a new project to it.
export CARGO_TARGET_DIR="$tmp/target" CARGO_BUILD_BUILD_DIR="$tmp/target"
git archive HEAD | tar -x -C "$tmp"
src=$tmp/crates/teamtype/src
run() {
    # A broken rule may also make a call never end. Building first, so that only the tests are timed.
    (cd "$tmp" && $CARGO test --locked -p teamtypev --lib --no-default-features \
        --config profile.test.package.teamtypev.opt-level=1 --no-run >"$tmp/log" 2>&1 || exit
    code=0 # The simulation takes minutes, so only if the other tests notice nothing.
    for tests in "files::tests store::tests" files_sim; do
        # shellcheck disable=SC2086 # several words
        timeout 600 $CARGO test --locked -p teamtypev --lib --no-default-features \
            --config profile.test.package.teamtypev.opt-level=1 -- $tests >"$tmp/log" 2>&1 || { code=$?; break; }
    done
    [ $code != 124 ] || echo "test result: FAILED panicked at a call that
never ends" >>"$tmp/log"; exit $code)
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
mut no_wait file_core.rs 's/^    if !quiet {$/    if false {/'
mut outside_not_merged file_core.rs 's/merge: Some(Merge { base, outside }),/merge: None,/'
mut merged_twice file_core.rs 's/state: State::Clean { base: place },/state: State::Clean { base: copy(\&base) },/'
mut exchange_not_noticed file_core.rs 's/step_to(State::Clean { base: new }, Act::Watch { name, base });/step_to(State::Clean { base }, Act::Watch { name, base: new });/'
mut exchange_assumed file_core.rs 's/step_to(State::Clean { base }, Act::Watch { name, base: new });/step_to(State::Clean { base: new }, Act::Watch { name, base });/'
mut absence_is_evidence file_core.rs 's/holds(&stage, &base) \&\& base.is_some()/matches!(stage, Look::Nothing)/'
mut late_write_dropped file_core.rs 's/File { .. } => if holds(&look, base) {/File { .. } => if true {/'
# how the glue finds out
mut quiet_at_once files.rs 's/QUIET: Duration = Duration::from_millis(200)/QUIET: Duration = Duration::from_millis(0)/'
mut open_files_not_asked files.rs 's/let open = sandbox::staged_open_to_write(.*;/let open = Some(vec![]);/'
mut no_lock store.rs 's/Err(TryLockError::WouldBlock) => Ok(false)/Err(TryLockError::WouldBlock) => Ok(true)/'
mut kept_only_while_open files.rs 's/^const KEEP: Duration = Duration::from_secs(120)/const KEEP: Duration = Duration::from_secs(0)/'
mut one_look_after_a_pause files.rs 's/duration_since(last\.seen) <= MAX_BUSY/duration_since(last.seen) <= KEEP * 9999/'
# merging
mut same_place_twice files.rs 's/Some((j, common(&change\.inserted, &is_own, &theirs)?))/None::<(usize, Common)>/'
mut part_of_a_line_dropped files.rs 's/(long\.len() == short\.len() || .*$/(true || has_word(short))/'
mut blank_lines_are_the_same_text files.rs 's/ \&\& has_word(short))$/)/'
mut typed_here_twice files.rs 's/&theirs, &is_own())/\&theirs, \&[])/'
mut text_of_others_taken_for_own files.rs 's/is_own\.then_some(\*c)/Some(*c)/'
mut typed_since_guessed files.rs 's/^        let since = from\.and_then(|from| {$/        let since = from.filter(|_| false).and_then(|from| {/'
mut half_a_character_counts files.rs 's/ \&\& std::str::from_utf8(bytes)\.is_ok()//'
mut edit_after_a_gap files.rs 's/^            ensure!(n - last == 1.*$//'
# whatever is left to do has its time
mut displaced_files_never_wake files.rs 's/^            \.chain(self\.next_sweep)$//'
mut failures_never_wake files.rs 's/^        self\.at = now + now\.duration_since(since).*/        self.at = now + (now.duration_since(since) + KEEP) * 9999;/'
mut asks_for_the_past files.rs 's/^            \.min()$/            .min().map(|at| at - QUIET)/'
mut unused_files_pile_up files.rs 's/^                Duration::ZERO$/                KEEP/'
mut peers_change_not_marked files.rs 's/PatchEffect::FileChange(delta) => self\.mark(delta\.file_path)/PatchEffect::FileChange(_) => {}/'
mut new_files_are_private sandbox.rs 's/0o600 } else { 0o666/0o600 } else { 0o600/'
mut another_text_taken_for_the_base store.rs 's/ensure!(is_it(&content),/ensure!(true,/'
# who opened what we wrote
mut opened_files_go_at_once written.rs 's/^                        file\.content = None;$//'
mut open_files_taken_for_closed written.rs 's/^                            file\.n_open += 1;$//'
# a power cut
mut not_noted_as_unsynced files.rs 's/^    entry\.synced_ns <= UNSYNCED || /    false || /'
mut written_again_unnoticed files.rs 's/^            \&\& entry\.synced_ns != synced_ns(at\.changed_ns)$/            \&\& false/'
mut undone_moves_merged files.rs 's/^        if !self\.suspects\.contains_key(path) {$/        if true {/'
mut changes_since_the_restart_undone files.rs 's/^    store::boot_ns()\.is_some_and(.*$/    false/'
mut torn_files_merged files.rs 's/^    store::boot_ns()\.is_some_and(.*$/    true/'
mut vanished_files_deleted files.rs 's/(None, ..) => is_name_known,/(None, ..) => true,/'
mut deleted_files_restored files.rs 's/(None, ..) => is_name_known,/(None, ..) => false,/'
mut changed_from_any_version files.rs 's/=> distance(known, found),$/=> (0, 0),/'
mut no_copy_of_what_goes files.rs 's/^        ours\.filter(|_| !is_all_there),$/        ours.filter(|_| false),/'
mut made_files_taken_for_missing files.rs 's/at\.changed_ns, true);$/at.changed_ns, false);/'
mut never_brought_to_the_disk files.rs 's/^            \.chain(self\.next_sync)$//'
# the order: nothing happens before it is saved
mut exchange_without_save files.rs 's/^            self\.save()?;$/            let _ = self.save();/'
# one save has all that belongs together
mut failed_save_forgotten files.rs 's/^        self\.store\.save(&changed)?;/        let saved = self.store.save(\&changed); self.saved_heads.clone_from(\&heads); saved?;/'
mut cursor_of_the_document files.rs 's/self\.doc\.save_after(&self\.saved_heads)/self.doc.save_incremental()/'
mut entries_not_saved store.rs 's/for (path, entry) in &changed\.files {/for (path, entry) in changed.files.iter().take(0) {/'
mut displaced_not_saved store.rs 's/for (name, displaced) in &changed\.displaced {/for (name, displaced) in changed.displaced.iter().take(0) {/'
mut applied_not_saved files.rs 's/^        self\.changed_sessions\.insert.*$//'
mut forgotten_not_saved files.rs 's/^            self\.changed_sessions\.insert.*$//'
exit $bad
