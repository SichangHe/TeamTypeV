// SPDX-FileCopyrightText: 2026 Sichang He
//
// SPDX-License-Identifier: AGPL-3.0-or-later

//! The order in which forwarded Git jobs run, without any I/O: `git_forward`'s worker only
//! carries it out. One job runs at a time; the others wait in arrival order.
//!
//! The worker makes a `Running` when it starts a job and `ended` consumes it, handing out the
//! next job, so in the worker's flow "idle with jobs waiting" does not occur. (The type cannot
//! stop a caller from holding on to a `Running` after its job ended.)

use std::collections::VecDeque;

/// How many jobs may wait behind the running one. Further arrivals stay in the channel, whose
/// bound pushes back on the clients.
pub const MAX_WAITING: usize = 32;

/// A job started and the jobs behind it.
#[derive(Debug)]
#[must_use = "dropping it loses the jobs that wait; end it with `ended`"]
pub struct Running<J> {
    waiting: VecDeque<J>,
}

impl<J> Running<J> {
    /// A job starts with no one waiting.
    pub fn start() -> Self {
        Self {
            waiting: VecDeque::new(),
        }
    }

    /// Whether another job may wait.
    pub fn has_room(&self) -> bool {
        self.waiting.len() < MAX_WAITING
    }

    /// A job arrives behind the running one. At `MAX_WAITING` it is given back.
    pub fn wait(&mut self, job: J) -> Result<(), J> {
        if !self.has_room() {
            return Err(job);
        }
        self.waiting.push_back(job);
        Ok(())
    }

    /// The running job ended (finished, failed, was skipped...). The next job to run, with the
    /// state in which it runs; `None` means nothing waits and the worker is idle.
    #[must_use = "the next job must run"]
    pub fn ended(mut self) -> Option<(J, Self)> {
        let next = self.waiting.pop_front()?;
        Some((next, self))
    }
}

#[cfg(test)]
mod tests {
    use rand::{RngExt, SeedableRng, rngs::StdRng};

    use super::*;

    /// Random arrivals and endings against a plain list of the jobs that arrived and did not end
    /// (the first one runs): jobs run one at a time, in arrival order, each exactly once; the
    /// worker is idle exactly when that list is empty; at most `MAX_WAITING` wait, and a full
    /// queue gives a job back; everything that arrived ran once the arrivals stop and the jobs end.
    fn run_seed(seed: u64, steps: usize) {
        let mut rng = StdRng::seed_from_u64(seed);
        let mut state: Option<Running<u32>> = None;
        let mut pending: VecDeque<u32> = VecDeque::new();
        let mut started = vec![];
        let mut n_arrived = 0;
        for step in 0..steps + MAX_WAITING * 4 {
            if step < steps && rng.random_bool(0.55) {
                let job = n_arrived;
                n_arrived += 1;
                if let Some(busy) = state.as_mut() {
                    let full = pending.len() > MAX_WAITING;
                    assert_eq!(busy.has_room(), !full, "seed {seed}");
                    match busy.wait(job) {
                        Ok(()) => pending.push_back(job),
                        Err(back) => {
                            assert!(full && back == job, "seed {seed}: refused with room");
                            n_arrived -= 1;
                        }
                    }
                } else {
                    assert!(pending.is_empty(), "seed {seed}: idle with jobs pending");
                    state = Some(Running::start());
                    pending.push_back(job);
                    started.push(job);
                }
            } else if let Some(busy) = state.take() {
                assert!(pending.pop_front().is_some(), "seed {seed}");
                if let Some((next, busy)) = busy.ended() {
                    assert_eq!(pending.front(), Some(&next), "seed {seed}: not in order");
                    state = Some(busy);
                    started.push(next);
                } else {
                    assert!(pending.is_empty(), "seed {seed}: idle with waiting jobs");
                }
            }
            assert_eq!(state.is_some(), !pending.is_empty(), "seed {seed}");
            assert!(pending.len() <= MAX_WAITING + 1, "seed {seed}");
        }
        assert!(state.is_none(), "seed {seed}: a job never ended");
        assert_eq!(
            started,
            (0..n_arrived).collect::<Vec<_>>(),
            "seed {seed}: jobs lost, repeated or reordered"
        );
    }

    #[test]
    fn jobs_run_one_at_a_time_in_arrival_order_and_the_worker_never_idles_with_waiting_jobs() {
        let n = std::env::var("RACE_SEEDS")
            .ok()
            .and_then(|s| s.parse().ok())
            .unwrap_or(300);
        for seed in 0..n {
            run_seed(40_000 + seed, 200);
        }
    }
}
