#!/usr/bin/env bash
# SPDX-FileCopyrightText: 2026 Sichang He
# SPDX-License-Identifier: AGPL-3.0-or-later
# Real daemons: Git runs on the sharer, with no .git at either joiner.
# Needs a built teamtype and Git. Prints only failures.
set -eu
root=$(cd "$(dirname "$0")/../.." && pwd)
export TEAMTYPE_BINARY=${TEAMTYPE_BINARY:-$root/target/debug/teamtype}
work=$(mktemp -d "${TMPDIR:-/tmp}/teamtype-git-forward.XXXXXX")
pids=()
success=
cleanup() {
    kill "${pids[@]}" 2>/dev/null || true
    wait 2>/dev/null || true
    if [ -n "$success" ]; then rm -rf "$work"; else echo "FAIL: kept $work" >&2; fi
}
trap cleanup EXIT
fail() { echo "FAIL: $*" >&2; exit 1; }
eventually() {
    for _ in $(seq 300); do
        "$@" && return 0
        sleep 0.2
    done
    return 1
}
in_dir() { local dir=$1; shift; (cd "$work/$dir" && "$@"); }
remote() { local dir=$1; shift; in_dir "$dir" "$TEAMTYPE_BINARY" git "$@" </dev/null; }
start() {
    local dir=$1; shift
    (cd "$work/$dir" && exec "$TEAMTYPE_BINARY" "$@" </dev/null >>"$work/$dir.log" 2>&1) &
    last_pid=$!
    pids+=("$last_pid")
}
has_text() { [ "$(cat "$work/$1/f.txt" 2>/dev/null)" = "$2" ]; }
mkdir -p "$work/a/.teamtype" "$work/b/.teamtype" "$work/c/.teamtype"
in_dir a git init -q
in_dir a git config user.name Sharer
in_dir a git config user.email sharer@example.test
printf 'one\n' >"$work/a/f.txt"
mkdir "$work/a/sub"
printf 'nested\n' >"$work/a/sub/n.txt"
in_dir a git add .
in_dir a git commit -qm initial
in_dir a git branch original
printf '#!/bin/sh\n# Installed by teamtype\nexit 1\n' >"$work/a/.git/hooks/reference-transaction"
chmod +x "$work/a/.git/hooks/reference-transaction"
start a share --no-join-code --show-secret-address
sharer=$last_pid
eventually grep -aq 'peer=' "$work/a.log" || fail 'sharer printed no address'
for peer in b c; do
    grep -aoE 'peer=[^ ]+' "$work/a.log" >"$work/$peer/.teamtype/config"
    start "$peer" join
    eventually has_text "$peer" one || fail "$peer did not receive initial files"
    [ ! -e "$work/$peer/.git" ] || fail "$peer received .git"
done
[ ! -e "$work/a/.git/hooks/reference-transaction" ] || fail 'legacy hook remains'
remote b status --porcelain >"$work/remote"
in_dir a git --no-pager -c color.ui=false status --porcelain >"$work/local"
cmp "$work/local" "$work/remote" || fail 'status differs'
printf 'two\n' >"$work/b/f.txt"
remote b diff >"$work/remote"
in_dir a git --no-pager -c color.ui=false diff >"$work/local"
cmp "$work/local" "$work/remote" || fail 'diff differs'
remote b add f.txt
remote b commit -qm forwarded
[ "$(in_dir a git show HEAD:f.txt)" = two ] || fail 'commit lacks edit'
[ "$(remote b log -1 --format=%s)" = forwarded ] || fail 'log lacks commit'
for n in $(seq 10); do
    printf 'immediate-%s\n' "$n" >"$work/b/f.txt"
    remote b commit -qam "barrier-$n"
    [ "$(in_dir a git show HEAD:f.txt)" = "immediate-$n" ] || fail "commit barrier lost edit $n"
done
remote b checkout -q original
eventually has_text b one || fail 'checkout did not change first joiner'
eventually has_text c one || fail 'checkout did not change second joiner'
[ "$(in_dir b/sub "$TEAMTYPE_BINARY" git ls-files)" = n.txt ] || fail 'relative working directory lost'
[ "$(in_dir b/sub ../.teamtype/bin/git ls-files)" = n.txt ] || fail 'installed wrapper failed'
printf 'stdin bytes\000\377' >"$work/input"
in_dir b "$TEAMTYPE_BINARY" git hash-object --stdin <"$work/input" >"$work/remote"
in_dir a git hash-object --stdin <"$work/input" >"$work/local"
cmp "$work/local" "$work/remote" || fail 'stdin differs'
set +e
remote b rev-parse --verify refs/heads/absent >"$work/remote" 2>"$work/remote.err"
remote_status=$?
in_dir a git --no-pager -c color.ui=false rev-parse --verify refs/heads/absent >"$work/local" 2>"$work/local.err"
local_status=$?
set -e
[ "$remote_status" = "$local_status" ] || fail 'exit status differs'
cmp "$work/local" "$work/remote" || fail 'failure stdout differs'
cmp "$work/local.err" "$work/remote.err" || fail 'failure stderr differs'
dd if=/dev/zero of="$work/input" bs=1048576 count=4 status=none
blob=$(in_dir a git hash-object -w --stdin <"$work/input")
remote b cat-file blob "$blob" >"$work/remote"
cmp "$work/input" "$work/remote" || fail 'large binary output differs'
serial='alias.serial=!printf start >> .teamtype/order; sleep 1; printf end >> .teamtype/order'
remote b -c "$serial" serial &
first=$!
remote c -c "$serial" serial &
second=$!
wait "$first" || fail 'first concurrent command failed'
wait "$second" || fail 'second concurrent command failed'
[ "$(cat "$work/a/.teamtype/order")" = startendstartend ] || fail 'forwarded Git commands overlapped'
if remote b commit --allow-empty >"$work/editor.out" 2>&1; then fail 'interactive editor unexpectedly succeeded'; fi
grep -q 'editor' "$work/editor.out" || fail 'missing editor diagnostic'
kill "$sharer"
wait "$sharer" 2>/dev/null || true
if timeout 15s bash -c 'cd "$1" && "$2" git status </dev/null' _ "$work/b" "$TEAMTYPE_BINARY" >"$work/offline" 2>&1; then
    fail 'offline command succeeded'
fi
grep -Eq 'offline|lost|did not answer' "$work/offline" || fail 'offline command lacked a diagnostic'
for peer in b c; do [ ! -e "$work/$peer/.git" ] || fail "$peer acquired .git"; done
success=yes
