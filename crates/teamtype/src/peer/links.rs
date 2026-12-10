// SPDX-License-Identifier: AGPL-3.0-or-later

//! The connection bookkeeping of one daemon as a pure state machine: [`Links::step`] takes an
//! [`Event`] and returns [`Effect`]s. It touches no network, clock or task; `EndpointActor`
//! performs the effects, and `links_sim_tests` drives many machines through random interleavings.

use std::collections::HashMap;
use std::collections::hash_map::Entry;
use std::time::Duration;

use iroh::PublicKey;

/// A connection that ends sooner than this after it started was probably refused (the peer's own
/// dial is in flight): redialing right away would repeat that many times a second.
const SHORT_LIVED: Duration = Duration::from_secs(5);
pub(super) const CONNECT_TIMEOUT: Duration = Duration::from_secs(15);
pub(super) const MAX_REFRESH_DELAY: Duration = Duration::from_mins(5);
/// Failed dials after which an incoming connection from the same peer is accepted.
const FAILURES_BEFORE_ACCEPTING: usize = 3;
const FLAPPING_WINDOW: Duration = Duration::from_mins(1);
const FLAPPING_CONNECTIONS: usize = 10;
/// Working connections lost within a minute that suggest two processes share one key.
const SHARED_KEY_LOSSES: usize = 10;
const RETRY_DELAY: Duration = Duration::from_secs(1);

/// Number of a connection attempt chain: a reconnect loop only continues while its generation is
/// the peer's current one.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub(super) struct Generation(pub(super) u64);

/// Names one Iroh connection. The shell keeps the real connection behind it.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub(super) struct ConnId(pub(super) u64);

/// Limits endpoint churn while allowing relay setup to finish.
pub(super) struct RelayRecovery {
    since: Duration,
    delay: Duration,
    restored: bool,
}

impl RelayRecovery {
    pub(super) fn new(now: Duration) -> Self {
        Self {
            since: now,
            delay: CONNECT_TIMEOUT,
            restored: false,
        }
    }

    pub(super) fn due(&mut self, now: Duration, live: bool, pending: bool) -> bool {
        if live {
            *self = Self::new(now);
        }
        let age = now.saturating_sub(self.since);
        !live
            && !pending
            && age >= CONNECT_TIMEOUT
            && (self.restored || (self.delay <= MAX_REFRESH_DELAY && age >= self.delay))
    }

    pub(super) fn network_restored(&mut self) {
        self.delay = CONNECT_TIMEOUT;
        self.restored = true;
    }

    pub(super) fn attempted(&mut self, now: Duration) {
        self.since = now;
        self.delay *= 2;
        self.restored = false;
    }
}

struct Live {
    conn: ConnId,
    since: Duration,
    /// The attempt chain that restarts when the connection ends.
    redial: Option<Generation>,
}

/// A peer this daemon was told to connect to.
#[derive(Default)]
struct DialInfo {
    /// Consecutive failed attempts.
    failures: usize,
    /// An attempt has started and its result has not been handled yet.
    in_flight: bool,
}

/// How a sync task ended, as far as the machine needs to tell.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Outcome {
    /// The peer closed the connection as a duplicate: not a loss.
    Refused,
    /// The handshake did not finish: a wrong passphrase or a stalled start, not a loss.
    NoHandshake,
    /// The connection worked and then ended.
    Synced,
    /// The task panicked.
    Crashed,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Role {
    Dialer,
    Acceptor,
}

/// A dial in progress.
#[derive(Clone, Copy, Debug)]
pub(super) struct Attempt {
    pub(super) peer: PublicKey,
    pub(super) previous_attempts: usize,
    pub(super) generation: Generation,
    pub(super) initial: bool,
}

#[derive(Clone, Copy, Debug)]
pub(super) enum Event {
    /// Connect to `peer`: the caller's request (`generation: None`, `initial` if it waits for the
    /// outcome) or the next attempt of a reconnect loop.
    Connect {
        peer: PublicKey,
        previous_attempts: usize,
        generation: Option<Generation>,
        initial: bool,
    },
    /// A dial finished; `conn` is the new connection if it worked.
    DialDone {
        attempt: Attempt,
        conn: Option<ConnId>,
    },
    /// The endpoint accepted a connection from `peer`.
    Incoming { peer: PublicKey, conn: ConnId },
    /// The sync task of `conn` has ended: the connection is gone.
    SyncEnded {
        peer: PublicKey,
        conn: ConnId,
        outcome: Outcome,
    },
    /// Periodic check of the endpoint's health.
    Tick {
        network_up: bool,
        relay_connected: bool,
        tunnels_live: bool,
        handshakes_pending: bool,
    },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Effect {
    /// Dial `peer`; report with [`Event::DialDone`] within a deadline.
    Dial {
        peer: PublicKey,
        previous_attempts: usize,
        generation: Generation,
        initial: bool,
        reset_dns: bool,
    },
    /// Send [`Event::Connect`] for the next attempt of the loop of `generation` after `after`.
    Retry {
        peer: PublicKey,
        previous_attempts: usize,
        generation: Generation,
        after: Duration,
    },
    /// Run the sync protocol over `conn`, then report [`Event::SyncEnded`]; `redial` is the
    /// attempt chain that the machine restarts then.
    StartSync {
        peer: PublicKey,
        conn: ConnId,
        role: Role,
        redial: Option<Generation>,
    },
    AbortSync {
        conn: ConnId,
    },
    Close {
        conn: ConnId,
    },
    /// Answer the caller of an `initial` connect: success, or the dial's error.
    Answer {
        ok: bool,
    },
    ResetDns,
    RefreshEndpoint,
    /// A connection that worked has ended and the machine will dial again.
    Lost {
        peer: PublicKey,
    },
    /// Connections from one peer keep being replaced.
    WarnFlapping {
        peer: PublicKey,
    },
    /// Working connections keep being lost.
    WarnSharedKey,
}

// 🧑 "cleanly separate IO from logic, have a large core made of pure functions and connect them
// with small surrounding IO/mutation code, then exploit the pure core for reproducibility e.g.
// simulation tests."
pub(super) struct Links {
    my_id: PublicKey,
    /// Peers this daemon was told to connect to. It keeps reconnecting to them whenever it has no
    /// live connection to them, whoever started the connection that just ended.
    dialed: HashMap<PublicKey, DialInfo>,
    generations: HashMap<PublicKey, Generation>,
    next_generation: u64,
    /// The connection whose sync task runs, per peer.
    live: HashMap<PublicKey, Live>,
    /// Dials whose result has not been handled.
    dialing: HashMap<PublicKey, Generation>,
    /// Recent connection times per peer, to notice two peers that share a key.
    recent: HashMap<PublicKey, Vec<Duration>>,
    /// Recent times at which a working connection was lost.
    losses: Vec<Duration>,
    /// Some peer has connected or been dialed: a daemon that shares or joins has an endpoint
    /// worth refreshing.
    had_peer: bool,
    short_lived: Duration,
    recovery: RelayRecovery,
    network_was_up: bool,
}

impl Links {
    pub(super) fn new(my_id: PublicKey, now: Duration) -> Self {
        Self {
            my_id,
            dialed: HashMap::new(),
            generations: HashMap::new(),
            next_generation: 0,
            live: HashMap::new(),
            dialing: HashMap::new(),
            recent: HashMap::new(),
            losses: vec![],
            had_peer: false,
            short_lived: SHORT_LIVED,
            recovery: RelayRecovery::new(now),
            network_was_up: true,
        }
    }

    pub(super) fn live_conn(&self, peer: PublicKey) -> Option<ConnId> {
        self.live.get(&peer).map(|live| live.conn)
    }

    #[cfg(test)]
    pub(super) fn is_live(&self, peer: PublicKey) -> bool {
        self.live_conn(peer).is_some()
    }

    #[cfg(test)]
    pub(super) fn had_peer(&self) -> bool {
        self.had_peer
    }

    /// A connection that ends sooner than this after it started is redialed after a delay.
    #[cfg(test)]
    pub(super) fn set_short_lived(&mut self, short_lived: Duration) {
        self.short_lived = short_lived;
    }

    /// What the maps may hold: only peers that are live or were told to connect (and, for a
    /// moment, strangers that connected recently).
    #[cfg(test)]
    pub(super) fn check_bounds(&self) -> Result<(), String> {
        if let Some(peer) = self
            .generations
            .keys()
            .find(|peer| !self.dialed.contains_key(*peer) && !self.live.contains_key(*peer))
        {
            return Err(format!("a generation is kept for {peer:?}, which is gone"));
        }
        if let Some(peer) = self.dialing.keys().find(|p| !self.dialed.contains_key(*p)) {
            return Err(format!("a dial of {peer:?} is tracked but never was told"));
        }
        if let Some(peer) = self
            .live
            .keys()
            .find(|p| !self.generations.contains_key(*p))
        {
            return Err(format!("a live connection to {peer:?} has no generation"));
        }
        Ok(())
    }

    #[cfg(test)]
    pub(super) fn n_recent(&self) -> usize {
        self.recent.len()
    }

    #[cfg(test)]
    pub(super) fn generation(&self, peer: PublicKey) -> Option<Generation> {
        self.generations.get(&peer).copied()
    }

    #[cfg(test)]
    pub(super) fn seed_generation(&mut self, peer: PublicKey, generation: u64) {
        self.generations.insert(peer, Generation(generation));
    }

    #[cfg(test)]
    pub(super) fn seed_dial(&mut self, peer: PublicKey, failures: usize, in_flight: bool) {
        self.dialed.insert(
            peer,
            DialInfo {
                failures,
                in_flight,
            },
        );
    }

    pub(super) fn step(&mut self, now: Duration, event: Event) -> Vec<Effect> {
        let mut out = vec![];
        match event {
            Event::Connect {
                peer,
                previous_attempts,
                generation,
                initial,
            } => self.connect(peer, previous_attempts, generation, initial, &mut out),
            Event::DialDone { attempt, conn } => self.dial_done(now, attempt, conn, &mut out),
            Event::Incoming { peer, conn } => self.incoming(now, peer, conn, &mut out),
            Event::SyncEnded {
                peer,
                conn,
                outcome,
            } => {
                // A replaced connection's task also ends, and is ignored.
                if self.live_conn(peer) == Some(conn)
                    && let Some(live) = self.live.remove(&peer)
                {
                    self.sync_ended(now, peer, &live, outcome, &mut out);
                }
            }
            Event::Tick {
                network_up,
                relay_connected,
                tunnels_live,
                handshakes_pending,
            } => {
                if network_up && !self.network_was_up {
                    self.recovery.network_restored();
                    out.push(Effect::ResetDns);
                }
                self.network_was_up = network_up;
                self.prune_recent(now);
                let live = !self.live.is_empty() || tunnels_live || relay_connected;
                let pending =
                    handshakes_pending || (!self.recovery.restored && !self.dialing.is_empty());
                if self.recovery.due(now, live, pending) && network_up && self.had_peer {
                    self.recovery.attempted(now);
                    out.push(Effect::RefreshEndpoint);
                }
            }
        }
        out
    }

    /// The live connection `live` to `peer` has ended.
    fn sync_ended(
        &mut self,
        now: Duration,
        peer: PublicKey,
        live: &Live,
        outcome: Outcome,
        out: &mut Vec<Effect>,
    ) {
        let Some(generation) = live.redial else {
            // A stranger that came and went: nothing to remember.
            if !self.dialed.contains_key(&peer) {
                self.generations.remove(&peer);
            }
            return;
        };
        if outcome == Outcome::Synced {
            out.push(Effect::Lost { peer });
            self.losses
                .retain(|at| now.saturating_sub(*at) < FLAPPING_WINDOW);
            self.losses.push(now);
            if self.losses.len() == SHARED_KEY_LOSSES {
                out.push(Effect::WarnSharedKey);
            }
        }
        if now.saturating_sub(live.since) < self.short_lived {
            out.push(Effect::Retry {
                peer,
                previous_attempts: 1,
                generation,
                after: RETRY_DELAY,
            });
        } else {
            self.connect(peer, 1, Some(generation), false, out);
        }
    }

    fn prune_recent(&mut self, now: Duration) {
        self.recent.retain(|_, times| {
            times.retain(|at| now.saturating_sub(*at) < FLAPPING_WINDOW);
            !times.is_empty()
        });
    }

    fn connect(
        &mut self,
        peer: PublicKey,
        previous_attempts: usize,
        generation: Option<Generation>,
        initial: bool,
        out: &mut Vec<Effect>,
    ) {
        if let Some(generation) = generation
            && self.generations.get(&peer) != Some(&generation)
        {
            return; // A newer attempt chain superseded this reconnect.
        }
        if generation.is_some() && self.live.contains_key(&peer) {
            // Some connection to this peer works (for example theirs, which we accepted): this
            // reconnect loop is done; the next lost connection starts a new one.
            return;
        }
        if generation.is_none() && self.live.contains_key(&peer) {
            // They connected first: keep that connection, and redial when it ends.
            self.dialed.entry(peer).or_default();
            if let (Some(live), Some(generation)) =
                (self.live.get_mut(&peer), self.generations.get(&peer))
            {
                live.redial = Some(*generation);
            }
            if initial {
                out.push(Effect::Answer { ok: true });
            }
            return;
        }
        self.dialed.entry(peer).or_default().in_flight = true;
        let generation = self.start_generation(peer, out);
        self.dialing.insert(peer, generation);
        out.push(Effect::Dial {
            peer,
            previous_attempts,
            generation,
            initial,
            reset_dns: previous_attempts > 0 && previous_attempts.is_multiple_of(3),
        });
    }

    fn dial_done(
        &mut self,
        now: Duration,
        attempt: Attempt,
        conn: Option<ConnId>,
        out: &mut Vec<Effect>,
    ) {
        let Attempt {
            peer,
            previous_attempts,
            generation,
            initial,
        } = attempt;
        if self.generations.get(&peer) != Some(&generation) {
            if initial {
                out.push(Effect::Answer { ok: true });
            }
            out.extend(conn.map(|conn| Effect::Close { conn }));
            return;
        }
        self.dialing.remove(&peer);
        if let Some(dial) = self.dialed.get_mut(&peer) {
            dial.in_flight = false;
            dial.failures = if conn.is_some() {
                0
            } else {
                previous_attempts + 1
            };
        }
        match conn {
            Some(conn) => {
                if initial {
                    out.push(Effect::Answer { ok: true });
                }
                if let Entry::Vacant(slot) = self.live.entry(peer) {
                    let redial = Some(generation);
                    slot.insert(Live {
                        conn,
                        since: now,
                        redial,
                    });
                    out.push(Effect::StartSync {
                        peer,
                        conn,
                        role: Role::Dialer,
                        redial,
                    });
                } else {
                    out.push(Effect::Close { conn });
                }
            }
            None if initial => out.push(Effect::Answer { ok: false }),
            None => out.push(Effect::Retry {
                peer,
                previous_attempts: previous_attempts + 1,
                generation,
                after: if previous_attempts == 0 {
                    Duration::ZERO
                } else {
                    RETRY_DELAY
                },
            }),
        }
    }

    fn incoming(&mut self, now: Duration, peer: PublicKey, conn: ConnId, out: &mut Vec<Effect>) {
        if self.refuses_duplicate(peer) {
            out.push(Effect::Close { conn });
            return;
        }
        self.prune_recent(now);
        let times = self.recent.entry(peer).or_default();
        times.push(now);
        if times.len() == FLAPPING_CONNECTIONS {
            out.push(Effect::WarnFlapping { peer });
        }
        // If we were told to connect to this peer, our reconnect loop keeps running (it ends on
        // its own while a connection is live), and the sync task restarts it when it ends.
        let redial = if self.dialed.contains_key(&peer) {
            out.extend(
                self.live
                    .remove(&peer)
                    .map(|live| Effect::AbortSync { conn: live.conn }),
            );
            self.generations.get(&peer).copied()
        } else {
            self.start_generation(peer, out);
            None
        };
        self.live.insert(
            peer,
            Live {
                conn,
                since: now,
                redial,
            },
        );
        out.push(Effect::StartSync {
            peer,
            conn,
            role: Role::Acceptor,
            redial,
        });
    }

    /// The daemon with the smaller id, told to connect to the peer, keeps the connection it
    /// dials and refuses the peer's incoming one; otherwise each would accept the other's and
    /// cancel its own, leaving none. It accepts theirs once its own dial has failed repeatedly
    /// (the peer is unreachable from here) and no attempt is in flight.
    pub(super) fn refuses_duplicate(&self, peer: PublicKey) -> bool {
        self.my_id.as_bytes() < peer.as_bytes()
            && self
                .dialed
                .get(&peer)
                .is_some_and(|dial| dial.failures < FAILURES_BEFORE_ACCEPTING || dial.in_flight)
    }

    /// Starts a new attempt chain for `peer`, replacing its live connection.
    fn start_generation(&mut self, peer: PublicKey, out: &mut Vec<Effect>) -> Generation {
        self.next_generation += 1;
        self.had_peer = true;
        out.extend(
            self.live
                .remove(&peer)
                .map(|live| Effect::AbortSync { conn: live.conn }),
        );
        let generation = Generation(self.next_generation);
        self.generations.insert(peer, generation);
        generation
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const RECONNECT_TIMEOUT: Duration = Duration::from_secs(2);

    #[test]
    fn relay_setup_and_offline_backoff() {
        let mut now = Duration::ZERO;
        let mut recovery = RelayRecovery::new(now);
        now += Duration::from_secs(5);
        assert!(!recovery.due(now, false, false));
        now += Duration::from_secs(10);
        assert!(recovery.due(now, false, false));
        recovery.attempted(now);
        assert_eq!(recovery.delay, Duration::from_secs(30));
        let mut replacements = 1;
        for _ in 0..900 {
            now += RECONNECT_TIMEOUT;
            if recovery.due(now, false, false) {
                recovery.attempted(now);
                replacements += 1;
            }
        }
        assert_eq!(replacements, 5, "offline replacements: {replacements}");
        now += Duration::from_hours(1);
        assert!(!recovery.due(now, false, false));
        assert!(!recovery.due(now, true, false));
        assert_eq!(recovery.delay, CONNECT_TIMEOUT);
    }

    #[test]
    fn direct_tunnels_and_handshakes_prevent_replacement() {
        let mut recovery = RelayRecovery::new(Duration::ZERO);
        assert!(!recovery.due(MAX_REFRESH_DELAY, false, true));
        assert!(recovery.due(MAX_REFRESH_DELAY, false, false));
        assert!(!recovery.due(MAX_REFRESH_DELAY, true, false));
    }

    #[test]
    fn restoration_resets_backoff_but_keeps_minimum_age() {
        let mut now = Duration::ZERO;
        let mut recovery = RelayRecovery::new(now);
        recovery.network_restored();
        assert!(!recovery.due(now, false, false));
        now += CONNECT_TIMEOUT;
        recovery.restored = false;
        recovery.delay = MAX_REFRESH_DELAY * 2;
        assert!(!recovery.due(now, false, false));
        recovery.network_restored();
        assert_eq!(recovery.delay, CONNECT_TIMEOUT);
        assert!(!recovery.due(now, false, true));
        assert!(recovery.due(now, false, false));
        recovery.attempted(now);
        assert!(!recovery.restored);
        assert!(!recovery.due(now, false, false));
    }

    fn key(n: u8) -> PublicKey {
        iroh::SecretKey::from_bytes(&[n; 32]).public()
    }

    /// A connection ends while the task that reports it is, in the actor, not yet counted as
    /// finished: the machine must still start the next attempt (it once ignored the request,
    /// leaving the pair disconnected for good).
    #[test]
    fn lost_connection_is_redialed_when_its_end_is_reported() {
        let (me, peer) = (key(1), key(2));
        let mut links = Links::new(me, Duration::ZERO);
        let connect = Event::Connect {
            peer,
            previous_attempts: 0,
            generation: None,
            initial: true,
        };
        let effects = links.step(Duration::ZERO, connect);
        let [Effect::Dial { generation, .. }] = effects[..] else {
            panic!("expected one dial, got {effects:?}");
        };
        let done = Event::DialDone {
            attempt: Attempt {
                peer,
                previous_attempts: 0,
                generation,
                initial: true,
            },
            conn: Some(ConnId(1)),
        };
        links.step(Duration::ZERO, done);
        let ended = Event::SyncEnded {
            peer,
            conn: ConnId(1),
            outcome: Outcome::Synced,
        };
        let effects = links.step(Duration::from_secs(60), ended);
        assert!(
            matches!(
                effects[..],
                [
                    Effect::Lost { .. },
                    Effect::Dial {
                        previous_attempts: 1,
                        ..
                    }
                ]
            ),
            "{effects:?}"
        );
    }

    /// A connection that the peer refused ends within a moment: dialing again at once would
    /// repeat that many times a second for as long as the peer's own dial is in flight.
    #[test]
    fn a_connection_that_ends_at_once_is_redialed_after_a_delay() {
        let (me, peer) = (key(1), key(2));
        let mut links = Links::new(me, Duration::ZERO);
        let start = Duration::from_secs(10);
        links.step(
            start,
            Event::Connect {
                peer,
                previous_attempts: 0,
                generation: None,
                initial: false,
            },
        );
        let generation = links.generation(peer).expect("a generation");
        let done = Event::DialDone {
            attempt: Attempt {
                peer,
                previous_attempts: 0,
                generation,
                initial: false,
            },
            conn: Some(ConnId(1)),
        };
        links.step(start, done);
        let ended = Event::SyncEnded {
            peer,
            conn: ConnId(1),
            outcome: Outcome::Refused,
        };
        let effects = links.step(start + Duration::from_millis(200), ended);
        assert_eq!(
            effects,
            [Effect::Retry {
                peer,
                previous_attempts: 1,
                generation,
                after: RETRY_DELAY
            }]
        );
    }

    /// A daemon told to connect to a peer that already connected to it keeps that connection
    /// (it used to drop it and dial again), and redials when it ends.
    #[test]
    fn connecting_to_a_peer_that_connected_first_keeps_their_connection() {
        let (me, peer) = (key(1), key(2));
        let mut links = Links::new(me, Duration::ZERO);
        links.step(
            Duration::ZERO,
            Event::Incoming {
                peer,
                conn: ConnId(1),
            },
        );
        let connect = Event::Connect {
            peer,
            previous_attempts: 0,
            generation: None,
            initial: true,
        };
        let effects = links.step(Duration::from_secs(1), connect);
        assert_eq!(effects, [Effect::Answer { ok: true }]);
        assert_eq!(links.live_conn(peer), Some(ConnId(1)));
        let ended = Event::SyncEnded {
            peer,
            conn: ConnId(1),
            outcome: Outcome::Synced,
        };
        let effects = links.step(Duration::from_secs(60), ended);
        assert!(
            matches!(
                effects[..],
                [
                    Effect::Lost { .. },
                    Effect::Dial {
                        previous_attempts: 1,
                        ..
                    }
                ]
            ),
            "{effects:?}"
        );
    }

    /// Connects to `peer` and lets the dial work: its connection `conn` is live, and redialed when
    /// it ends.
    fn connected(links: &mut Links, now: Duration, peer: PublicKey, conn: ConnId) {
        let connect = Event::Connect {
            peer,
            previous_attempts: 0,
            generation: None,
            initial: false,
        };
        links.step(now, connect);
        let generation = links.generation(peer).expect("a generation");
        let attempt = Attempt {
            peer,
            previous_attempts: 0,
            generation,
            initial: false,
        };
        let done = Event::DialDone {
            attempt,
            conn: Some(conn),
        };
        links.step(now, done);
    }

    /// Ends the connection to `peer` a minute after it started, counts what the machine says.
    fn ends(
        links: &mut Links,
        now: Duration,
        peer: PublicKey,
        conn: ConnId,
        outcome: Outcome,
    ) -> Vec<Effect> {
        let ended = Event::SyncEnded {
            peer,
            conn,
            outcome,
        };
        links.step(now, ended)
    }

    fn count(effects: &[Effect], wanted: fn(&Effect) -> bool) -> usize {
        effects.iter().filter(|e| wanted(e)).count()
    }

    /// Ten working connections lost within a minute are reported once, as a sign that two
    /// processes share a key; refused or unfinished ones, however many, are not losses.
    #[test]
    fn only_working_connections_count_as_losses() {
        let (me, peer) = (key(1), key(2));
        for (outcome, warns) in [
            (Outcome::Synced, 1),
            (Outcome::Refused, 0),
            (Outcome::NoHandshake, 0),
            (Outcome::Crashed, 0),
        ] {
            let mut links = Links::new(me, Duration::ZERO);
            let (mut lost, mut warnings) = (0, 0);
            for n in 0..25 {
                let now = Duration::from_secs(n * 2);
                connected(&mut links, now, peer, ConnId(n));
                let effects = ends(
                    &mut links,
                    now + Duration::from_secs(1),
                    peer,
                    ConnId(n),
                    outcome,
                );
                lost += count(&effects, |e| matches!(e, Effect::Lost { .. }));
                warnings += count(&effects, |e| matches!(e, Effect::WarnSharedKey));
            }
            assert_eq!(warnings, warns, "{outcome:?}");
            assert_eq!(lost, if warns == 1 { 25 } else { 0 }, "{outcome:?}");
        }
    }

    /// Losses spread over more than a minute are not a sign of anything.
    #[test]
    fn slow_losses_are_not_reported() {
        let (me, peer) = (key(1), key(2));
        let mut links = Links::new(me, Duration::ZERO);
        let mut warnings = 0;
        for n in 0..40 {
            let now = Duration::from_secs(n * 10);
            connected(&mut links, now, peer, ConnId(n));
            let effects = ends(
                &mut links,
                now + Duration::from_secs(1),
                peer,
                ConnId(n),
                Outcome::Synced,
            );
            warnings += count(&effects, |e| matches!(e, Effect::WarnSharedKey));
        }
        assert_eq!(warnings, 0);
    }

    /// Strangers that connect and leave leave nothing behind, however many there are.
    #[test]
    fn strangers_leave_no_state_behind() {
        let me = key(1);
        let mut links = Links::new(me, Duration::ZERO);
        for n in 0..200u8 {
            let stranger = key(n.saturating_add(2));
            let now = Duration::from_secs(u64::from(n));
            let incoming = Event::Incoming {
                peer: stranger,
                conn: ConnId(u64::from(n)),
            };
            links.step(now, incoming);
            assert_eq!(links.check_bounds(), Ok(()));
            let effects = ends(
                &mut links,
                now,
                stranger,
                ConnId(u64::from(n)),
                Outcome::Synced,
            );
            assert!(
                effects.is_empty(),
                "a stranger's end is not a loss: {effects:?}"
            );
            assert_eq!(links.check_bounds(), Ok(()));
        }
        assert!(links.generations.is_empty());
        assert!(links.dialed.is_empty());
        assert!(links.had_peer());
        // their connection times are forgotten once a tick finds them old
        let tick = Event::Tick {
            network_up: true,
            relay_connected: true,
            tunnels_live: false,
            handshakes_pending: false,
        };
        links.step(Duration::from_secs(400), tick);
        assert_eq!(links.n_recent(), 0);
    }

    /// Ten connections from one peer within a minute are reported once, as a sign that two
    /// processes share a key.
    #[test]
    fn rapid_reconnections_of_one_peer_are_reported_once() {
        let (me, peer) = (key(1), key(2));
        let mut links = Links::new(me, Duration::ZERO);
        let mut warnings = 0;
        for n in 0..25 {
            let incoming = Event::Incoming {
                peer,
                conn: ConnId(n),
            };
            let effects = links.step(Duration::from_secs(n), incoming);
            warnings += effects
                .iter()
                .filter(|e| matches!(e, Effect::WarnFlapping { .. }))
                .count();
        }
        assert_eq!(warnings, 1);
    }
}
