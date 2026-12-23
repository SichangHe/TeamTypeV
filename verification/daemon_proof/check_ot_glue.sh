#!/bin/sh
# Verifies ot_glue_link.rs (the `OtOp` glue of ot.rs meets what ot_core.rs trusts), then runs
# mutants of the glue copies that Verus must each reject (a mutant that does not compile is an
# error of this script). Needs Verus (VERUS=...).
set -eu
V=${VERUS:-verus}
cd -- "$(dirname -- "$0")"
F=ot_glue_link.rs
res() { (cd "$1" && "$V" "$F" --verify-root 2>&1 || true) | grep 'verification results' || echo 'did not compile'; }
echo "== $F"; out=$(res .); echo "$out"
echo "$out" | grep -q ' 0 errors' || exit 1
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
cp len_link.rs tp1_id.rs "$tmp"
mut() { # name, sed expression
    sed "$2" "$F" > "$tmp/$F"
    cmp -s "$F" "$tmp/$F" && { echo "BAD mutant $1 did not change the file"; exit 1; }
    out=$(res "$tmp")
    echo "$out" | grep -q ' [1-9][0-9]* errors' || { echo "BAD mutant $1 not rejected by the verifier: $out"; exit 1; }
    echo "ok mutant $1 rejected: $out"
}
mut transform_wo_padding_mine 's/my_op_seq.retain(diff as u64);/my_op_seq.retain(0);/'
mut transform_wo_padding_theirs 's/their_op_seq.retain(diff as u64);/their_op_seq.retain(0);/'
mut transform_result_swapped 's/^    r$/    (r.1, r.0)/'
mut apply_wo_padding 's/op_seq.retain((doc_chars - op_seq.base_len) as u64);/op_seq.retain(0);/'
mut fits_reversed 's/o.base_len <= num_chars(d)/o.base_len >= num_chars(d)/'
