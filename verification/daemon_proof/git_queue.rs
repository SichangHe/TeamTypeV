// (authored by agents) Verus proof of the order of forwarded Git jobs and of the deferral of file
// writes around them. Source modeled: `git_queue.rs` (`Running`) and `git_forward.rs` (`work`,
// `run`): one job runs at a time, the others wait in arrival order; every ending of a job
// (finished, failed, panicked, client gone, skipped) releases the deferral and hands out the next
// job, and only once the job's Git process group is gone (`git_alive` false). Invariant,
// preserved by every step: the jobs that ended, the running one and the waiting ones are exactly
// the arrived jobs in arrival order (none lost, repeated or reordered); at most max_waiting()
// wait; when nothing runs nothing waits, nothing is deferred and no Git runs; a Git that runs
// belongs to the running job, so the next job never starts a second Git beside it.
//
// Not proved here:
// - The model assumes that every way a job's task can end takes the `End` step (calls
//   `GitFinished`). That the code does so, after `stop_group` has killed and reaped the group,
//   is checked by the tests of `git_forward.rs` (a panic or an early error after the spawn, with
//   a Git that ignores SIGTERM and SIGHUP), not by this model.
// - `git_alive` is a flag: there are no processes, signals or timeouts. `Reap` stands for
//   `stop_group` (or the normal `wait`) having succeeded; whether it can fail is not modeled
//   (the code logs a warning and goes on if the group survives SIGKILL).
// - Liveness: nothing here says that a job ends, or that a waiting job eventually runs.
use vstd::prelude::*;
verus! {

pub open spec fn max_waiting() -> nat { 32 }

pub struct Q {
    pub arrived: Seq<nat>,
    pub gone: Seq<nat>,
    pub running: Option<nat>,
    pub waiting: Seq<nat>,
    pub deferring: bool,
    /// The running job's Git process group exists (spawned, not yet killed and reaped).
    pub git_alive: bool,
}

pub enum Step {
    Arrive(nat),
    /// `GitStarted` with `defer`: file writes wait until the job ends.
    Defer,
    /// `execute` spawned Git for the running job.
    Spawn,
    /// The group is gone: Git exited and was waited for, or `stop_group` killed and reaped it.
    Reap,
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
    && (s.git_alive ==> s.running.is_some())
}

// A job arrives only when it may wait (`has_room`) or can start at once.
pub open spec fn allowed(s: Q, st: Step) -> bool {
    match st {
        Step::Arrive(_) => s.running.is_none() || s.waiting.len() < max_waiting(),
        Step::Defer => s.running.is_some(),
        Step::Spawn => s.running.is_some() && !s.git_alive,
        Step::Reap => s.git_alive,
        // Only once the Git of the job is gone: the deferral is released and the next job starts.
        Step::End => s.running.is_some() && !s.git_alive,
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
        Step::Spawn => Q { git_alive: true, ..s },
        Step::Reap => Q { git_alive: false, ..s },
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
    Q { arrived: Seq::empty(), gone: Seq::empty(), running: None, waiting: Seq::empty(), deferring: false, git_alive: false }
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
        Step::Spawn => {}
        Step::Reap => {}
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

// The deferral is released, and the next job started, only when no Git of the finished job runs.
proof fn end_only_when_git_is_gone(s: Q)
    requires inv(s), allowed(s, Step::End),
    ensures !s.git_alive, !next(s, Step::End).git_alive,
{}

// No deferral outlives the jobs: with nothing running, writes are not deferred.
proof fn no_deferral_without_a_job(s: Q)
    requires inv(s), s.running.is_none(),
    ensures !s.deferring, !s.git_alive,
{}

fn main() {}
}
