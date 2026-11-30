// Who a forwarded Git command commits as. Source modeled: git_identity.rs `decide` and
// `Identity::is_valid`; the daemon sets GIT_AUTHOR_* / GIT_COMMITTER_* only from `Decision::Use`
// (git_forward.rs, the job runner). Identities are modeled as numbers with a validity predicate.
use vstd::prelude::*;
verus! {

pub enum Policy { Off, Any, Allowed(Seq<nat>) }

pub enum Decision { Use(nat), Sharer, Refused }

pub uninterp spec fn valid(i: nat) -> bool;

pub open spec fn decide(p: Policy, requested: Option<nat>) -> Decision {
    match requested {
        None => Decision::Sharer,
        Some(i) => if !valid(i) {
            Decision::Refused
        } else {
            match p {
                Policy::Off => Decision::Refused,
                Policy::Any => Decision::Use(i),
                Policy::Allowed(list) => if list.contains(i) { Decision::Use(i) } else { Decision::Refused },
            }
        },
    }
}

// Whatever is used was sent by the guest, is valid, and is allowed by the policy.
proof fn theorem_use_is_sent_valid_and_allowed(p: Policy, r: Option<nat>, i: nat)
    requires decide(p, r) == Decision::Use(i),
    ensures
        r == Some(i),
        valid(i),
        match p {
            Policy::Off => false,
            Policy::Any => true,
            Policy::Allowed(list) => list.contains(i),
        },
{}

// The default policy never uses a guest's identity.
proof fn theorem_off_never_uses(r: Option<nat>, i: nat)
    ensures decide(Policy::Off, r) !== Decision::Use(i),
{}

// A guest that sent nothing is run as the sharer.
proof fn theorem_nothing_sent_is_sharer(p: Policy)
    ensures decide(p, None) == Decision::Sharer,
{}

// Non-vacuity: an allowed valid identity is used.
proof fn witness(i: nat)
    requires valid(i),
    ensures
        decide(Policy::Any, Some(i)) == Decision::Use(i),
        decide(Policy::Allowed(seq![i]), Some(i)) == Decision::Use(i),
{
    assert(seq![i][0] == i);
    assert(seq![i].contains(i));
}

} // verus!
fn main() {}
