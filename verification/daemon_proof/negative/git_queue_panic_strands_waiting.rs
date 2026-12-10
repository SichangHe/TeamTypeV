// (authored by agents) Negative control of `git_queue.rs`: the old worker, whose single task died
// with a panicking job. Its supervisor did release the deferral; what was lost was the queue: the
// jobs that waited were never handed out and every later Git failed with "Git worker stopped".
// The invariant "waiting jobs have a worker that will hand them out" breaks. Must report errors.
use vstd::prelude::*;
verus! {

pub struct Q {
    pub running: Option<nat>,
    pub waiting: Seq<nat>,
    pub deferring: bool,
    pub worker_alive: bool,
}

pub open spec fn inv(s: Q) -> bool {
    (s.running.is_none() ==> !s.deferring)
    && (s.waiting.len() > 0 ==> s.worker_alive)
}

// The ending of a panicking job: the deferral is released, the worker task is gone.
pub open spec fn end_panicked(s: Q) -> Q {
    Q { running: None, deferring: false, worker_alive: false, ..s }
}

proof fn end_inv(s: Q)
    requires inv(s), s.running.is_some(),
    ensures inv(end_panicked(s)),
{}

fn main() {}
}
