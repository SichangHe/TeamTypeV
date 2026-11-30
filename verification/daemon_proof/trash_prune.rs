// Bound on the trash folder. Source modeled: trash.rs `to_prune`: entries oldest first, the
// oldest are deleted until at most `max_entries` entries and `max_total` bytes stay, but the
// newest always stays.
use vstd::prelude::*;
verus! {

pub open spec fn total(s: Seq<nat>) -> nat
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { s[0] + total(s.drop_first()) }
}

pub open spec fn drop_while_over(s: Seq<nat>, d: int, max_total: nat) -> int
    decreases s.len() - d,
{
    if 0 <= d && d + 1 < s.len() && total(s.subrange(d, s.len() as int)) > max_total {
        drop_while_over(s, d + 1, max_total)
    } else {
        d
    }
}

pub open spec fn to_prune(s: Seq<nat>, max_entries: nat, max_total: nat) -> int {
    drop_while_over(s, if s.len() > max_entries { s.len() - max_entries } else { 0 }, max_total)
}

proof fn lemma_loop(s: Seq<nat>, d: int, max_total: nat)
    requires 0 <= d < s.len(),
    ensures
        d <= drop_while_over(s, d, max_total) < s.len(),
        total(s.subrange(drop_while_over(s, d, max_total), s.len() as int)) <= max_total
            || drop_while_over(s, d, max_total) == s.len() - 1,
    decreases s.len() - d,
{
    if d + 1 < s.len() && total(s.subrange(d, s.len() as int)) > max_total {
        lemma_loop(s, d + 1, max_total);
    }
}

// At most `max_entries` entries stay, the newest stays, and the bytes that stay are within the
// bound unless only the newest entry is left.
proof fn theorem_bounded(s: Seq<nat>, max_entries: nat, max_total: nat)
    requires s.len() > 0, max_entries >= 1,
    ensures
        to_prune(s, max_entries, max_total) < s.len(),
        s.len() - to_prune(s, max_entries, max_total) <= max_entries,
        total(s.subrange(to_prune(s, max_entries, max_total), s.len() as int)) <= max_total
            || s.len() - to_prune(s, max_entries, max_total) == 1,
{
    let d0: int = if s.len() > max_entries { s.len() - max_entries } else { 0 };
    lemma_loop(s, d0, max_total);
}

// Non-vacuity: three entries of 10 with room for 20 bytes and 5 entries drops the oldest one.
proof fn witness() {
    let s = seq![10nat, 10nat, 10nat];
    assert(s.subrange(0, 3) =~= s);
    assert(s.subrange(1, 3) =~= seq![10nat, 10nat]);
    assert(s.subrange(1, 3).drop_first() =~= seq![10nat]);
    assert(s.subrange(1, 3).drop_first().drop_first() =~= Seq::<nat>::empty());
    assert(s.drop_first() =~= seq![10nat, 10nat]);
    assert(s.drop_first().drop_first() =~= seq![10nat]);
    assert(s.drop_first().drop_first().drop_first() =~= Seq::<nat>::empty());
    reveal_with_fuel(total, 4);
    reveal_with_fuel(drop_while_over, 3);
    assert(total(s) == 30);
    assert(total(s.subrange(1, 3)) == 20);
    assert(to_prune(s, 5, 20) == 1);
}

} // verus!
fn main() {}
