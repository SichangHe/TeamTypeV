// SPDX-FileCopyrightText: 2026 Sichang He
//
// SPDX-License-Identifier: AGPL-3.0-or-later

//! The order in which forwarded Git jobs run, without any I/O: `git_forward`'s worker only
//! carries it out. One job runs at a time; the others wait in arrival order.
//!
//! A `Running` value exists exactly while a job runs, so "idle with jobs waiting" cannot be
//! represented: the end of a job hands out the next one.

use std::collections::VecDeque;

/// How many jobs may wait behind the running one. Further arrivals stay in the channel, whose
/// bound pushes back on the clients.
pub const MAX_WAITING: usize = 32;

/// A job started and the jobs behind it.
#[derive(Debug)]
pub struct Running<J> {
    waiting: VecDeque<J>,
}

impl<J> Default for Running<J> {
    /// The state in which a job starts with no one behind it.
    fn default() -> Self {
        Self {
            waiting: VecDeque::new(),
        }
    }
}

impl<J> Running<J> {
    /// Whether another job may wait.
    pub fn has_room(&self) -> bool {
        self.waiting.len() < MAX_WAITING
    }

    /// A job arrives behind the running one. Callers receive no more jobs than there is room for
    /// (`has_room`).
    pub fn wait(&mut self, job: J) {
        self.waiting.push_back(job);
    }

    /// The running job ended (finished, failed, was skipped...). The next job to run, with the
    /// state in which it runs; `None` means nothing waits and the worker is idle.
    pub fn ended(mut self) -> Option<(J, Self)> {
        let next = self.waiting.pop_front()?;
        Some((next, self))
    }
}

#[cfg(test)]
mod tests {
    use rand::{RngExt, SeedableRng, rngs::StdRng};

    use super::*;

    /// Random arrivals and endings against a plain list: jobs run one at a time, in arrival
    /// order, each exactly once; the worker is never idle while a job waits; at most
    /// `MAX_WAITING` wait; everything that arrived has run once the arrivals stop and the jobs end.
    fn run_seed(seed: u64, steps: usize) {
        let mut rng = StdRng::seed_from_u64(seed);
        let mut state: Option<Running<u32>> = None;
        let mut running: Option<u32> = None;
        let mut model: VecDeque<u32> = VecDeque::new();
        let mut started = vec![];
        let mut n_arrived = 0;
        for step in 0..steps + MAX_WAITING * 4 {
            let arrive = step < steps && rng.random_bool(0.55);
            if arrive && state.as_ref().is_none_or(Running::has_room) {
                let job = n_arrived;
                n_arrived += 1;
                match state.as_mut() {
                    Some(busy) => {
                        busy.wait(job);
                        model.push_back(job);
                    }
                    None => {
                        state = Some(Running::default());
                        running = Some(job);
                        started.push(job);
                    }
                }
            } else if let Some(busy) = state.take() {
                match busy.ended() {
                    Some((next, busy)) => {
                        assert_eq!(model.pop_front(), Some(next), "seed {seed}: not in order");
                        state = Some(busy);
                        running = Some(next);
                        started.push(next);
                    }
                    None => {
                        assert!(model.is_empty(), "seed {seed}: idle with waiting jobs");
                        running = None;
                    }
                }
            }
            assert_eq!(state.is_some(), running.is_some(), "seed {seed}");
            assert!(model.len() <= MAX_WAITING, "seed {seed}");
            if let Some(busy) = &state {
                assert_eq!(busy.has_room(), model.len() < MAX_WAITING, "seed {seed}");
            }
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
