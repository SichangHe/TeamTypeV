#!/bin/sh
# SPDX-FileCopyrightText: 2026 Steven Hé (Sīchàng) <stevensichanghe@gmail.com>
# SPDX-License-Identifier: AGPL-3.0-or-later
# Verifies agent_keep.rs and agent_keep_link.rs, then runs mutants that must each fail verification.
# The mutants are made in a temporary copy of the directory layout (the proofs import
# ../daemon_proof/*.rs by path). Needs Verus (VERUS=...); about 2 GiB of RAM per run.
set -eu
V=${VERUS:-/hdd1/sichangheagent/vl_meeting_work/tools/verus-x86-linux/verus}
cd -- "$(dirname -- "$0")"
here=$(pwd)
res() { # the results line, else the first error (Verus can crash after reporting an error)
    o=$("$V" "$@" 2>&1 || true)
    echo "$o" | grep 'verification results' || echo "$o" | grep -m1 '^error' || echo 'did not compile'
}
fail=0
ok() { echo "== $1"; out=$(cd "$here" && res "$2" --verify-root); echo "$out"; echo "$out" | grep -q ' 0 errors' || fail=1; }
ok agent_keep.rs agent_keep.rs
ok agent_keep_link.rs agent_keep_link.rs
echo "== daemon_proof/tp1_id.rs (the transform/retain/insert it relies on)"
out=$(cd ../daemon_proof && res tp1_id.rs); echo "$out"; echo "$out" | grep -q ' 0 errors' || fail=1
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
# mut NAME FILE-IN-REPO SED-EXPR MAIN-FILE [VERUS-FLAGS]: mutate FILE, verify MAIN in the copied layout
mut() {
    name=$1; file=$2; expr=$3; main=$4; flags=${5:-}
    rm -rf "$tmp/w"; mkdir -p "$tmp/w"
    cp -r "$here" "$tmp/w/agent_keep"; cp -r "$here/../daemon_proof" "$tmp/w/daemon_proof"
    case $file in ../*) dst=$tmp/w/${file#../} ;; *) dst=$tmp/w/agent_keep/$file ;; esac
    sed "$expr" "$here/$file" > "$dst"
    cmp -s "$here/$file" "$dst" && { echo "BAD mutant $name did not change $file"; exit 1; }
    out=$(cd "$tmp/w/$(dirname "$main")" && res "$(basename "$main")" $flags || true)
    echo "$out" | grep -q ' 0 errors' && { echo "BAD mutant $name verified"; fail=1; return; }
    echo "ok mutant $name rejected: $out"
}
# the ops are not padded to equal base lengths before they are transformed
mut no_padding ../daemon_proof/panic_wired.rs 's/{ pad(m, (base_len_of(t) - base_len_of(m)) as nat) } else { m }/{ m } else { m }/' agent_keep/agent_keep.rs --verify-root
# only the first daemon edit is rebased over
mut later_edits_not_rebased ../daemon_proof/panic_wired.rs 's/let r = tt(tr_their(fm, ft), q.drop_first());/let r = tt(o, q.drop_first());/' agent_keep/agent_keep.rs --verify-root
# an agent edit with two inserted runs is not covered
mut two_inserted_runs agent_keep.rs '/^        insn_m(o) <= 1,$/d' agent_keep/agent_keep.rs --verify-root
# the transform drops the first side's / the second side's inserted text
mut transform_drops_agent_insert ../daemon_proof/tp1_id.rs 's/^                    a_prime.insert(s.as_str());/                    a_prime.retain(0);/' daemon_proof/tp1_id.rs
mut transform_drops_editor_insert ../daemon_proof/tp1_id.rs 's/^                    b_prime.insert(s.as_str());/                    b_prime.retain(0);/' daemon_proof/tp1_id.rs
exit $fail
