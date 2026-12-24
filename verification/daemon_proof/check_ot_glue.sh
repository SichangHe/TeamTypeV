#!/bin/sh
# Verifies len_link.rs and ot_glue_link.rs (the OT facts that the models and ot_core.rs trust hold
# for the crate copy and for the `OtOp` glue of ot.rs), then runs mutants that Verus must each
# reject (a mutant that does not compile is an error of this script). Needs Verus (VERUS=...).
set -eu
V=${VERUS:-verus}
cd -- "$(dirname -- "$0")"
res() { (cd "$1" && "$V" "$2" --verify-root 2>&1 || true) | grep 'verification results' || echo 'did not compile'; }
for f in len_link.rs ot_glue_link.rs; do
    echo "== $f"; out=$(res . "$f"); echo "$out"
    echo "$out" | grep -q ' 0 errors' || exit 1
done
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
mut() { # name, file, sed expression
    cp tp1_id.rs len_link.rs ot_glue_link.rs "$tmp"
    sed "$3" "$2" > "$tmp/$2"
    cmp -s "$2" "$tmp/$2" && { echo "BAD mutant $1 did not change $2"; exit 1; }
    out=$(res "$tmp" "$2")
    echo "$out" | grep -q ' [1-9][0-9]* errors' || { echo "BAD mutant $1 not rejected by the verifier: $out"; exit 1; }
    echo "ok mutant $1 rejected: $out"
}
mut tp1_result_swapped len_link.rs 's/^    r$/    (r.1, r.0)/'
mut pad_ap_wo_retain len_link.rs '/^pub fn pad_ap/,/^}/s/x.retain(n);/x.retain(0);/'
mut transform_wo_padding_mine ot_glue_link.rs 's/my_op_seq.retain(diff as u64);/my_op_seq.retain(0);/'
mut transform_wo_padding_theirs ot_glue_link.rs 's/their_op_seq.retain(diff as u64);/their_op_seq.retain(0);/'
mut transform_result_swapped ot_glue_link.rs 's/^    r$/    (r.1, r.0)/'
mut apply_wo_padding ot_glue_link.rs 's/op_seq.retain((doc_chars - op_seq.base_len) as u64);/op_seq.retain(0);/'
# TP1 alone accepts this one: only the ensures about typed text reject it
mut merge_deletes_all ot_glue_link.rs '/src: `my_op_seq.transform/r negative/ot_glue_deletes_all.rs.txt
/src: `my_op_seq.transform/,/^\/\/ corr-end/d'
mut fits_reversed ot_glue_link.rs 's/o.base_len <= num_chars(d)/o.base_len >= num_chars(d)/'
