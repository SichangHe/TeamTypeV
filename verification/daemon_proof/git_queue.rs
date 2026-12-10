// (authored by agents) Verus proof of the order of forwarded Git jobs and of the deferral of file
// writes around them. Source modeled: `git_queue.rs` (`Running`) and `git_forward.rs` (`work`,
// `run`): one job runs at a time, the others wait in arrival order; every ending of a job
// (finished, failed, panicked, client gone, skipped) releases the deferral and hands out the next
// job. Invariant, preserved by every step: the jobs that ended, the running one and the waiting
// ones are exactly the arrived jobs in arrival order (none lost, repeated or reordered); at most
// max_waiting() wait; when nothing runs nothing waits and nothing is deferred.
use vstd::prelude::*;
verus! {

pub open spec fn max_waiting() -> nat { 32 }

pub struct Q {
    pub arrived: Seq<nat>,
    pub gone: Seq<nat>,
    pub running: Option<nat>,
    pub waiting: Seq<nat>,
    pub deferring: bool,
}

pub enum Step {
    Arrive(nat),
    /// `GitStarted` with `defer`: file writes wait until the job ends.
    Defer,
    /// The job ended in any way: `execute` or the worker's error path calls `GitFinished`.
    End,
}

pub open spec fn running_seq(r: Option<nat>) -> Seq<nat> {
    match r { Some(j) => seq![j], None => Seq::empty() }
}

pub open spec fn inv(s: Q) -> bool {
    s.gone + running_seq(s.running) + s.waiting == s.arrived
    && s.waiting.len() <= max_waiting()
    && (s.running.is_none() ==> s.waiting.len() == 0 && !s.deferring)
}

// A job arrives only when it may wait (`has_room`) or can start at once.
pub open spec fn allowed(s: Q, st: Step) -> bool {
    match st {
        Step::Arrive(_) => s.running.is_none() || s.waiting.len() < max_waiting(),
        Step::Defer => s.running.is_some(),
        Step::End => s.running.is_some(),
    }
}

pub open spec fn next(s: Q, st: Step) -> Q {
    match st {
        Step::Arrive(j) => if s.running.is_none() {
            Q { arrived: s.arrived.push(j), running: Some(j), ..s }
        } else {
            Q { arrived: s.arrived.push(j), waiting: s.waiting.push(j), ..s }
        },
        Step::Defer => Q { deferring: true, ..s },
        Step::End => {
            let r = s.running.unwrap();
            if s.waiting.len() > 0 {
                Q {
                    gone: s.gone.push(r),
                    running: Some(s.waiting[0]),
                    waiting: s.waiting.subrange(1, s.waiting.len() as int),
                    deferring: false,
                    ..s
                }
            } else {
                Q { gone: s.gone.push(r), running: None, deferring: false, ..s }
            }
        }
    }
}

pub open spec fn init() -> Q {
    Q { arrived: Seq::empty(), gone: Seq::empty(), running: None, waiting: Seq::empty(), deferring: false }
}

proof fn init_inv()
    ensures inv(init()),
{
    assert(init().gone + running_seq(init().running) + init().waiting =~= init().arrived);
}

proof fn step_inv(s: Q, st: Step)
    requires inv(s), allowed(s, st),
    ensures inv(next(s, st)),
{
    let n = next(s, st);
    match st {
        Step::Arrive(j) => {
            if s.running.is_none() {
                assert(n.gone + running_seq(n.running) + n.waiting =~= n.arrived);
            } else {
                assert(n.gone + running_seq(n.running) + n.waiting =~= n.arrived);
            }
        }
        Step::Defer => {}
        Step::End => {
            let r = s.running.unwrap();
            if s.waiting.len() > 0 {
                assert(n.gone + running_seq(n.running) + n.waiting =~= n.arrived);
            } else {
                assert(n.gone + running_seq(n.running) + n.waiting =~= n.arrived);
            }
        }
    }
}

// No stall: whenever a job ends and others wait, the first of them runs next.
proof fn end_hands_out_the_next_job(s: Q)
    requires inv(s), s.running.is_some(), s.waiting.len() > 0,
    ensures next(s, Step::End).running == Some(s.waiting[0]),
{}

// No deferral outlives the jobs: with nothing running, writes are not deferred.
proof fn no_deferral_without_a_job(s: Q)
    requires inv(s), s.running.is_none(),
    ensures !s.deferring,
{}

fn main() {}
}
