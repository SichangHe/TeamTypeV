#!/bin/sh
# link_proof.rs = ../automerge_proof/patch_fidelity.rs (mod am) + boundary.rs (mod bnd) + link_bridge.rs.txt
cd "$(dirname "$0")" || exit 1
{ echo "mod am {"; grep -v '^fn main() {}$' ../automerge_proof/patch_fidelity.rs; echo "}";
  echo "mod bnd {"; grep -v '^fn main() {}$' boundary.rs; echo "}";
  cat link_bridge.rs.txt; echo; echo "fn main() {}"; } > link_proof.rs
python3 - <<'PY'
s=open("link_proof.rs").read()
o="            if exists|i: int| 0 <= i < m && #[trigger] am::resets(ps[i], k, be, af) {"; assert o in s
# n17: drop the shape condition
o2="        forall|k: int| k >= 0 ==> #[trigger] am::am_contract(ps, m, k, be, af) && shape(ps.subrange(0, m), k, be, af),"; assert o2 in s
open("negative/n17_link_no_shape.rs","w").write(s.replace(o2,"        forall|k: int| k >= 0 ==> #[trigger] am::am_contract(ps, m, k, be, af),"))
PY
