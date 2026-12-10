// (authored by agents) Negative control of `git_queue.rs`: a job whose task ended (a panic) releases
// the deferral and hands out the next job while the job's Git process group still runs, because the
// worker did not stop the group first (it was only sent SIGTERM and a delayed SIGKILL). The
// invariant "a Git that runs belongs to the running job" breaks: the next job's Git starts beside
// it. Must report errors.
use vstd::prelude::*;
verus! {

pub struct Q {
    pub running: Option<nat>,
    pub waiting: Seq<nat>,
    pub deferring: bool,
    pub git_alive: bool,
}

pub open spec fn inv(s: Q) -> bool {
    s.git_alive ==> s.running.is_some()
}

// `End` without requiring `!git_alive`.
pub open spec fn end_panicked(s: Q) -> Q {
    if s.waiting.len() > 0 {
        Q { running: Some(s.waiting[0]), waiting: s.waiting.subrange(1, s.waiting.len() as int), deferring: false, ..s }
    } else {
        Q { running: None, deferring: false, ..s }
    }
}

proof fn end_inv(s: Q)
    requires inv(s), s.running.is_some(),
    ensures inv(end_panicked(s)),
{}

fn main() {}
}
