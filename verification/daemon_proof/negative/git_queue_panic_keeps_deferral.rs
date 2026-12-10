// (authored by agents) Negative control of `git_queue.rs`: an ending that does not release the
// deferral (the old worker, whose task died with a panicking job) breaks the invariant. Must
// report errors.
use vstd::prelude::*;
verus! {

pub struct Q {
    pub running: Option<nat>,
    pub waiting: Seq<nat>,
    pub deferring: bool,
}

pub open spec fn inv(s: Q) -> bool {
    s.running.is_none() ==> s.waiting.len() == 0 && !s.deferring
}

// The ending of a panicking job leaves `deferring` as it was.
pub open spec fn end_panicked(s: Q) -> Q {
    Q { running: None, waiting: Seq::empty(), ..s }
}

proof fn end_inv(s: Q)
    requires inv(s), s.running.is_some(), s.waiting.len() == 0,
    ensures inv(end_panicked(s)),
{}

fn main() {}
}
