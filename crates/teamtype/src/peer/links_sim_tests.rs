// SPDX-License-Identifier: AGPL-3.0-or-later

//! A deterministic world for the connection state machine ([`Links`]): several daemons, each a
//! `Links`, joined by a simulated network with a logical clock. Seeded randomness interleaves
//! dials, accepted connections, simultaneous mutual dials, lost and stalled connections, daemon
//! restarts (same id or a new one), network and relay outages, partitions and timer ticks.
//!
//! The world performs the effects the way `EndpointActor` does: a sync task whose connection is
//! gone still counts as running until the actor has handled its report.
//! After the faults stop and timers fire, every pair of daemons that was told to connect must be
//! joined by exactly one live connection, with one sync task at each end. `LINKS_SEEDS` sets the
//! number of seeds per test; `LINKS_SEED` runs one seed with its trace printed.

use std::collections::{BTreeMap, HashMap, HashSet};
use std::time::Duration;

use iroh::{PublicKey, SecretKey};
use rand::{RngExt, SeedableRng, rngs::StdRng};

use super::links::{Attempt, CONNECT_TIMEOUT, ConnId, Effect, Event, Links, Outcome};
use super::{PEER_TIMEOUT as STALL, RECONNECT_TIMEOUT as TICK, RETRY_CONNECT_TIMEOUT};
use crate::daemon::{INITIAL_CONNECT_ATTEMPTS, INITIAL_CONNECT_RETRY_DELAY};

/// Relay setup after a network outage ends by itself within this long (about 16 s backoff).
const SELF_HEAL: Duration = Duration::from_secs(18);
/// Virtual time after the last fault in which everything must settle: a daemon that restarted
/// just before gives up on a dead id after five tries of 17 s.
const SETTLE: Duration = Duration::from_secs(240);
/// The most dials of one daemon to one peer within [`DIAL_WINDOW`]. A refused connection is
/// redialed after one second, so a few dozen dials in that window are a connection storm.
const MAX_DIALS: usize = 12;
const DIAL_WINDOW: Duration = Duration::from_secs(10);
/// A connection that ends sooner than this after it started never finished its handshake.
const HANDSHAKE: Duration = Duration::from_millis(300);
const STABLE_FOR: Duration = Duration::from_secs(30);
/// Seeds in which at least one told pair is still there to be checked at the end.
const MIN_SEEDS_WITH_PAIRS_PERCENT: usize = 80;

fn ms(n: u64) -> Duration {
    Duration::from_millis(n)
}

fn secs(n: u64) -> Duration {
    Duration::from_secs(n)
}

fn key_with_number(n: u64) -> PublicKey {
    let mut bytes = [7; 32];
    bytes[..8].copy_from_slice(&n.to_be_bytes());
    SecretKey::from_bytes(&bytes).public()
}

#[derive(Clone, Copy)]
enum Msg {
    /// An event for the daemon's state machine, dropped if it restarted since.
    Deliver {
        node: usize,
        epoch: u64,
        event: Event,
    },
    Tick {
        node: usize,
        epoch: u64,
    },
    /// The sync task of `conn` notices the connection is gone and runs its tail.
    TaskEnds {
        node: usize,
        epoch: u64,
        conn: ConnId,
    },
    Kill {
        conn: ConnId,
    },
    Start {
        node: usize,
    },
    NetworkUp {
        node: usize,
    },
    RelayUp {
        node: usize,
    },
    Heal {
        a: usize,
        b: usize,
    },
    Unblock {
        from: usize,
        to: usize,
    },
}

struct SimConn {
    dialer: usize,
    acceptor: usize,
    alive: bool,
    born: Duration,
    /// A daemon closed it as a duplicate.
    refused: bool,
    /// A sync task failed its handshake (wrong passphrase) and closed it.
    bad_handshake: bool,
}

struct Task {
    peer: PublicKey,
    /// The connection is gone and the task has stopped; `Links` has not heard yet.
    ended: bool,
}

#[expect(clippy::struct_excessive_bools)]
struct Node {
    key: PublicKey,
    epoch: u64,
    up: bool,
    /// The daemon gave up connecting and quit.
    exited: bool,
    links: Links,
    tasks: BTreeMap<ConnId, Task>,
    /// Peers this daemon is configured to connect to: slot and the id it was given.
    told: Vec<(usize, PublicKey)>,
    network_up: bool,
    relay_up: bool,
    /// The home relay is connected from this time on (when the network and relay are up).
    relay_ready_at: Duration,
    handshakes: usize,
    /// When this daemon dialed each peer.
    dials: HashMap<PublicKey, Vec<Duration>>,
    initial_failures: HashMap<PublicKey, usize>,
    /// When a sync task of this daemon ended after a finished handshake.
    synced_ends: Vec<Duration>,
    /// When each peer connected to this daemon.
    arrivals: HashMap<PublicKey, Vec<Duration>>,
    /// Why the last initial dial of each peer failed.
    failed_because: HashMap<PublicKey, &'static str>,
    /// What the last tick saw, for the endpoint-refresh oracles.
    network_was_up: bool,
    restored_at: Option<Duration>,
    refreshes_since_live: usize,
    restorations_since_live: usize,
}

pub(super) struct World {
    rng: StdRng,
    now: Duration,
    seq: u64,
    queue: BTreeMap<(Duration, u64), Msg>,
    nodes: Vec<Node>,
    conns: HashMap<ConnId, SimConn>,
    next_conn: u64,
    next_key: u64,
    partitions: HashSet<(usize, usize)>,
    /// Dials from the first to the second fail.
    blocked: HashSet<(usize, usize)>,
    /// No delay is much longer than the others.
    calm: bool,
    /// How many times a daemon dialed.
    dials: usize,
    trace: Vec<String>,
    names: HashMap<String, String>,
    verbose: bool,
    violation: Option<String>,
    faults: bool,
    /// Daemons that gave up connecting and quit.
    exits: usize,
}

impl World {
    fn new(seed: u64, n: usize, verbose: bool) -> Self {
        let mut world = Self {
            rng: StdRng::seed_from_u64(seed),
            now: Duration::ZERO,
            seq: 0,
            queue: BTreeMap::new(),
            nodes: vec![],
            conns: HashMap::new(),
            next_conn: 0,
            next_key: 0,
            partitions: HashSet::new(),
            blocked: HashSet::new(),
            calm: false,
            dials: 0,
            trace: vec![],
            names: HashMap::new(),
            verbose,
            violation: None,
            faults: true,
            exits: 0,
        };
        for node in 0..n {
            let key = world.fresh_key(node);
            world.nodes.push(Node {
                key,
                epoch: 0,
                up: true,
                exited: false,
                links: Links::new(key, Duration::ZERO),
                tasks: BTreeMap::new(),
                told: vec![],
                network_up: true,
                relay_up: true,
                relay_ready_at: Duration::ZERO,
                handshakes: 0,
                dials: HashMap::new(),
                initial_failures: HashMap::new(),
                synced_ends: vec![],
                arrivals: HashMap::new(),
                failed_because: HashMap::new(),
                network_was_up: true,
                restored_at: None,
                refreshes_since_live: 0,
                restorations_since_live: 0,
            });
            world.at(ms(1), Msg::Tick { node, epoch: 0 });
        }
        world
    }

    fn fresh_key(&mut self, node: usize) -> PublicKey {
        self.next_key += 1;
        let key = key_with_number(self.next_key);
        self.names
            .insert(format!("{key:?}"), format!("k{}@n{node}", self.next_key));
        key
    }

    fn name(&self, key: PublicKey) -> String {
        self.names
            .get(&format!("{key:?}"))
            .cloned()
            .unwrap_or_else(|| "?".into())
    }

    fn log(&mut self, line: &str) {
        let mut line = format!("{:>9.3}s {line}", self.now.as_secs_f64());
        for (debug, name) in &self.names {
            line = line.replace(debug, name);
        }
        if self.verbose {
            println!("{line}");
        }
        self.trace.push(line);
    }

    fn fail(&mut self, what: String) {
        if self.violation.is_none() {
            self.violation = Some(what);
        }
    }

    fn at(&mut self, delay: Duration, msg: Msg) {
        self.seq += 1;
        self.queue.insert((self.now + delay, self.seq), msg);
    }

    /// Mostly short delays, sometimes long ones, so that messages overtake each other.
    fn jitter(&mut self, max_ms: u64) -> Duration {
        let scale = if !self.calm && self.rng.random_bool(0.1) {
            20
        } else {
            1
        };
        ms(self.rng.random_range(0..=max_ms * scale))
    }

    /// Often none, so that the two ends of a mutual dial act at the same moment.
    fn lag(&mut self) -> Duration {
        if self.rng.random_bool(0.5) {
            Duration::ZERO
        } else {
            self.jitter(100)
        }
    }

    fn slot_of(&self, key: PublicKey) -> Option<usize> {
        self.nodes.iter().position(|node| node.key == key)
    }

    /// The daemon runs and its home relay is connected.
    fn usable(&self, node: usize) -> bool {
        let n = &self.nodes[node];
        n.up && !n.exited && self.relay_connected(node)
    }

    fn relay_connected(&self, node: usize) -> bool {
        let n = &self.nodes[node];
        self.now >= n.relay_ready_at && n.network_up && n.relay_up
    }

    /// Why a dial from `a` to `b` fails now, if it does.
    fn why_unreachable(&self, a: usize, b: usize) -> Option<&'static str> {
        if !self.usable(a) {
            Some("the dialer is offline")
        } else if !self.usable(b) {
            Some("the target is offline")
        } else if self.partitions.contains(&(a.min(b), a.max(b))) {
            Some("a partition")
        } else if self.blocked.contains(&(a, b)) {
            Some("the dial is blocked")
        } else {
            None
        }
    }

    fn deliver_later(&mut self, node: usize, delay: Duration, event: Event) {
        let epoch = self.nodes[node].epoch;
        self.at(delay, Msg::Deliver { node, epoch, event });
    }

    // ---- the shell: performs effects ----

    fn feed(&mut self, node: usize, event: Event) {
        if let Event::SyncEnded { conn, .. } = &event {
            self.nodes[node].tasks.remove(conn);
        }
        if !matches!(event, Event::Tick { .. }) {
            self.log(&format!("n{node} <- {event:?}"));
        }
        let stale = self.is_stale(node, &event);
        let initial_peer = match &event {
            Event::Connect {
                peer,
                initial: true,
                ..
            } => Some(*peer),
            Event::DialDone { attempt, .. } if attempt.initial => Some(attempt.peer),
            _ => None,
        };
        let tick_state = if let Event::Tick {
            network_up,
            relay_connected,
            handshakes_pending,
            ..
        } = &event
        {
            self.check_before_tick(node, *network_up, *relay_connected, *handshakes_pending);
            Some((*relay_connected, *handshakes_pending))
        } else {
            None
        };
        if let Event::Incoming { peer, .. } = &event {
            let now = self.now;
            let n = &mut self.nodes[node];
            n.handshakes -= 1;
            let times = n.arrivals.entry(*peer).or_default();
            times.retain(|at| now.saturating_sub(*at) < secs(70));
            times.push(now);
        }
        let effects = self.nodes[node].links.step(self.now, event);
        if !effects.is_empty() {
            self.log(&format!("n{node} -> {effects:?}"));
        }
        if stale
            && effects
                .iter()
                .any(|e| !matches!(e, Effect::Answer { .. } | Effect::Close { .. }))
        {
            self.fail(format!("an outdated attempt was acted upon: {effects:?}"));
        }
        if let Some((relay_connected, handshakes_pending)) = tick_state {
            self.check_after_tick(node, &effects, relay_connected, handshakes_pending);
        }
        self.check_answers(&event, stale, &effects);
        for effect in effects {
            self.perform(node, effect, initial_peer);
        }
        self.check_tasks(node);
        if let Err(what) = self.nodes[node].links.check_bounds() {
            self.fail(format!("n{node} keeps state it should not: {what}"));
        }
    }

    fn perform(&mut self, node: usize, effect: Effect, initial_peer: Option<PublicKey>) {
        match effect {
            Effect::Dial {
                peer,
                previous_attempts,
                generation,
                initial,
                ..
            } => {
                let attempt = Attempt {
                    peer,
                    previous_attempts,
                    generation,
                    initial,
                };
                self.dial(node, attempt);
            }
            Effect::Retry {
                peer,
                previous_attempts,
                generation,
                after,
            } => self.deliver_later(
                node,
                after,
                Event::Connect {
                    peer,
                    previous_attempts,
                    generation: Some(generation),
                    initial: false,
                },
            ),
            Effect::StartSync { peer, conn, .. } => {
                if self.nodes[node].tasks.values().any(|t| t.peer == peer) {
                    self.fail(format!("second sync task for {}", self.name(peer)));
                }
                self.nodes[node]
                    .tasks
                    .insert(conn, Task { peer, ended: false });
                if !self.conns.get(&conn).is_some_and(|c| c.alive) {
                    self.schedule_task_end(node, conn, Duration::ZERO);
                }
            }
            Effect::AbortSync { conn } => {
                let Some(task) = self.nodes[node].tasks.remove(&conn) else {
                    self.fail("aborted a sync task that does not run".into());
                    return;
                };
                // The task's supervisor reports it, and `Links` must ignore that.
                let delay = self.jitter(100);
                let peer = task.peer;
                let outcome = Outcome::Crashed;
                let event = Event::SyncEnded {
                    peer,
                    conn,
                    outcome,
                };
                self.deliver_later(node, delay, event);
                self.kill(conn, Some(node));
            }
            Effect::Close { conn } => {
                if let Some(sim) = self.conns.get_mut(&conn) {
                    sim.refused = true;
                }
                self.kill(conn, Some(node));
            }
            Effect::Answer { ok } => {
                let Some(peer) = initial_peer else {
                    self.fail("an answer without a caller".into());
                    return;
                };
                if ok {
                    self.nodes[node].initial_failures.remove(&peer);
                } else {
                    if self.nodes[node].failed_because.remove(&peer).is_none() {
                        self.fail("an answer of failure that no failed dial explains".into());
                    }
                    let failures = self.nodes[node].initial_failures.entry(peer).or_default();
                    *failures += 1;
                    if *failures >= INITIAL_CONNECT_ATTEMPTS {
                        self.log(&format!("n{node} gives up connecting and quits"));
                        self.exits += 1;
                        self.take_down(node, true);
                    } else {
                        self.deliver_later(
                            node,
                            INITIAL_CONNECT_RETRY_DELAY,
                            Event::Connect {
                                peer,
                                previous_attempts: 0,
                                generation: None,
                                initial: true,
                            },
                        );
                    }
                }
            }
            Effect::ResetDns | Effect::Lost { .. } => {}
            Effect::WarnFlapping { peer } => {
                // No two daemons share an id here: the warning needs ten real arrivals.
                let now = self.now;
                let real = self.nodes[node].arrivals.get(&peer).map_or(0, |times| {
                    times
                        .iter()
                        .filter(|at| now.saturating_sub(**at) < secs(62))
                        .count()
                });
                if real < 10 {
                    self.fail(format!(
                        "n{node} warned that {} reconnects too often after {real} connections",
                        self.name(peer)
                    ));
                }
            }
            Effect::WarnSharedKey => {
                // No two daemons share an id here: the warning needs ten real losses.
                let now = self.now;
                let ends = &self.nodes[node].synced_ends;
                let real = ends
                    .iter()
                    .filter(|at| now.saturating_sub(**at) < secs(62))
                    .count();
                if real < 10 {
                    self.fail(format!(
                        "n{node} warned of a shared key after {real} lost connections"
                    ));
                }
            }
            Effect::RefreshEndpoint => {
                let n = &mut self.nodes[node];
                n.refreshes_since_live += 1;
                n.restored_at = None;
                if n.refreshes_since_live > 5 + n.restorations_since_live {
                    let (r, s) = (n.refreshes_since_live, n.restorations_since_live);
                    self.fail(format!(
                        "{r} endpoint refreshes in one outage ({s} restorations)"
                    ));
                }
                self.nodes[node].relay_ready_at = self.now;
            }
        }
    }

    /// The dial of `node` ends in a connection or, after a delay, a failure.
    fn dial(&mut self, node: usize, attempt: Attempt) {
        let peer = attempt.peer;
        if self.nodes[node].links.generation(peer) != Some(attempt.generation) {
            self.fail(format!(
                "dial of a stale generation {:?}",
                attempt.generation
            ));
        }
        self.dials += 1;
        let now = self.now;
        let times = self.nodes[node].dials.entry(peer).or_default();
        times.retain(|at| now.saturating_sub(*at) < DIAL_WINDOW);
        times.push(now);
        let burst = times.len();
        if burst > MAX_DIALS {
            self.fail(format!(
                "n{node} dialed {} {burst} times within {DIAL_WINDOW:?}",
                self.name(peer)
            ));
        }
        let target = self.slot_of(peer);
        let why = target.map_or(Some("the id is dead"), |t| self.why_unreachable(node, t));
        let Some(target) = target.filter(|_| why.is_none()) else {
            if let Some(why) = why.filter(|_| attempt.initial) {
                self.nodes[node].failed_because.insert(peer, why);
            }
            let timeout = if attempt.initial {
                CONNECT_TIMEOUT
            } else {
                RETRY_CONNECT_TIMEOUT
            };
            let after = if self.rng.random_bool(0.5) {
                timeout
            } else {
                ms(30) + self.jitter(500)
            };
            self.deliver_later(
                node,
                after,
                Event::DialDone {
                    attempt,
                    conn: None,
                },
            );
            return;
        };
        let id = ConnId(self.next_conn);
        self.next_conn += 1;
        self.conns.insert(
            id,
            SimConn {
                dialer: node,
                acceptor: target,
                alive: true,
                born: self.now,
                refused: false,
                bad_handshake: false,
            },
        );
        let rtt = if self.rng.random_bool(0.5) {
            ms(100)
        } else {
            ms(20) + self.jitter(300)
        };
        let lag = self.lag();
        self.deliver_later(
            node,
            rtt + lag,
            Event::DialDone {
                attempt,
                conn: Some(id),
            },
        );
        let dialer_key = self.nodes[node].key;
        let lag = self.lag();
        self.nodes[target].handshakes += 1;
        let incoming = Event::Incoming {
            peer: dialer_key,
            conn: id,
        };
        self.deliver_later(target, rtt + lag, incoming);
    }

    /// The connection is gone: its tasks notice shortly. `closer` closed it, and the other end
    /// hears of it only after the network delay.
    fn kill(&mut self, conn: ConnId, closer: Option<usize>) {
        let Some(sim) = self.conns.get_mut(&conn) else {
            return;
        };
        if !sim.alive {
            return;
        }
        sim.alive = false;
        let mut ends = vec![sim.dialer];
        if sim.acceptor != sim.dialer {
            ends.push(sim.acceptor);
        }
        for node in ends {
            if self.nodes[node].tasks.get(&conn).is_some_and(|t| !t.ended) {
                let travel = if closer.is_some_and(|c| c != node) {
                    ms(20) + self.jitter(300)
                } else {
                    Duration::ZERO
                };
                self.schedule_task_end(node, conn, travel);
            }
        }
    }

    fn schedule_task_end(&mut self, node: usize, conn: ConnId, travel: Duration) {
        let delay = travel + ms(5) + self.jitter(200);
        let epoch = self.nodes[node].epoch;
        self.at(delay, Msg::TaskEnds { node, epoch, conn });
    }

    /// How the sync task of `conn` ends, as `handle_peer` tells.
    fn outcome_of(&self, conn: ConnId) -> Outcome {
        match self.conns.get(&conn) {
            Some(sim) if sim.refused => Outcome::Refused,
            Some(sim) if sim.bad_handshake || self.now.saturating_sub(sim.born) < HANDSHAKE => {
                Outcome::NoHandshake
            }
            _ => Outcome::Synced,
        }
    }

    /// The task stops and its supervisor reports the end to the actor.
    fn task_ends(&mut self, node: usize, conn: ConnId) {
        let outcome = self.outcome_of(conn);
        let Some(task) = self.nodes[node].tasks.get_mut(&conn) else {
            return;
        };
        if task.ended {
            return;
        }
        task.ended = true;
        let peer = task.peer;
        if outcome == Outcome::Synced {
            let now = self.now;
            let ends = &mut self.nodes[node].synced_ends;
            ends.retain(|at| now.saturating_sub(*at) < secs(70));
            ends.push(now);
        }
        let delay = self.jitter(100);
        let event = Event::SyncEnded {
            peer,
            conn,
            outcome,
        };
        self.deliver_later(node, delay, event);
    }

    /// The daemon process stops: its connections and tasks vanish.
    fn take_down(&mut self, node: usize, exited: bool) {
        let n = &mut self.nodes[node];
        n.up = false;
        n.exited = exited;
        n.epoch += 1;
        n.tasks.clear();
        n.handshakes = 0;
        n.initial_failures.clear();
        let mine: Vec<ConnId> = self
            .conns
            .iter()
            .filter(|(_, c)| c.alive && (c.dialer == node || c.acceptor == node))
            .map(|(id, _)| *id)
            .collect();
        for conn in mine {
            self.kill(conn, None);
        }
    }

    fn start(&mut self, node: usize) {
        let delay = self.jitter(2000);
        let n = &mut self.nodes[node];
        n.up = true;
        n.epoch += 1;
        n.links = Links::new(n.key, self.now);
        n.network_was_up = true;
        n.restored_at = None;
        n.refreshes_since_live = 0;
        n.restorations_since_live = 0;
        n.dials.clear();
        n.synced_ends.clear();
        n.arrivals.clear();
        n.failed_because.clear();
        let epoch = n.epoch;
        let told = n.told.clone();
        n.relay_ready_at = self.now + delay;
        self.at(TICK, Msg::Tick { node, epoch });
        for (_, key) in told {
            let delay = self.jitter(300);
            self.deliver_later(node, delay, initial_connect(key));
        }
    }

    // ---- faults ----

    fn inject_fault(&mut self) {
        let n = self.nodes.len();
        let node = self.rng.random_range(0..n);
        match self.rng.random_range(0..22) {
            0..=2 => {
                let to = self.rng.random_range(0..n);
                self.tell(node, to);
            }
            3..=6 => {
                let alive: Vec<ConnId> = self
                    .conns
                    .iter()
                    .filter(|(_, c)| c.alive)
                    .map(|(id, _)| *id)
                    .collect();
                if !alive.is_empty() {
                    let mut alive = alive;
                    alive.sort();
                    let conn = alive[self.rng.random_range(0..alive.len())];
                    if self.rng.random_bool(0.6) {
                        self.log(&format!("fault: connection {conn:?} lost"));
                        self.kill(conn, None);
                    } else {
                        let at = STALL + self.jitter(3000);
                        self.log(&format!("fault: connection {conn:?} stalls"));
                        self.at(at, Msg::Kill { conn });
                    }
                }
            }
            7..=9 => {
                if self.nodes[node].up && !self.nodes[node].exited {
                    let new_id = self.rng.random_bool(0.3);
                    self.log(&format!("fault: n{node} restarts (new id: {new_id})"));
                    self.take_down(node, false);
                    if new_id {
                        let key = self.fresh_key(node);
                        self.nodes[node].key = key;
                    }
                    let down = self.jitter(2500);
                    self.at(down, Msg::Start { node });
                }
            }
            10..=11 => {
                if self.nodes[node].network_up {
                    let down = secs(self.rng.random_range(1..40));
                    self.log(&format!("fault: n{node} loses the network for {down:?}"));
                    self.nodes[node].network_up = false;
                    self.stall_conns_of(node);
                    self.at(down, Msg::NetworkUp { node });
                }
            }
            12..=13 => {
                if self.nodes[node].relay_up {
                    let down = secs(self.rng.random_range(1..90));
                    self.log(&format!("fault: n{node} loses the relay for {down:?}"));
                    self.nodes[node].relay_up = false;
                    self.stall_conns_of(node);
                    self.at(down, Msg::RelayUp { node });
                }
            }
            16..=17 => {
                // Dials from `node` to `other` fail while those from `other` work, as behind a NAT.
                let other = self.rng.random_range(0..n);
                if other != node && self.blocked.insert((node, other)) {
                    self.log(&format!("fault: n{node} cannot dial n{other}"));
                    if self.rng.random_bool(0.6) {
                        let heal = secs(self.rng.random_range(1..150));
                        self.at(
                            heal,
                            Msg::Unblock {
                                from: node,
                                to: other,
                            },
                        );
                    }
                }
            }
            18..=19 => self.fail_a_handshake(),
            20..=21 => self.stranger_connects(node),
            _ => {
                let other = self.rng.random_range(0..n);
                if other != node {
                    let (a, b) = (node.min(other), node.max(other));
                    if self.partitions.insert((a, b)) {
                        self.log(&format!("fault: n{a} and n{b} are partitioned"));
                        let conns: Vec<ConnId> = self
                            .conns
                            .iter()
                            .filter(|(_, c)| {
                                c.alive
                                    && (c.dialer.min(c.acceptor), c.dialer.max(c.acceptor))
                                        == (a, b)
                            })
                            .map(|(id, _)| *id)
                            .collect();
                        for conn in conns {
                            let at = STALL + self.jitter(2000);
                            self.at(at, Msg::Kill { conn });
                        }
                        let heal = secs(self.rng.random_range(1..40));
                        self.at(heal, Msg::Heal { a, b });
                    }
                }
            }
        }
    }

    /// A sync task ends at one end (a wrong passphrase, a handshake that timed out) while its
    /// connection is still up; closing it ends the task at the other end too.
    fn fail_a_handshake(&mut self) {
        let mut alive: Vec<ConnId> = self
            .conns
            .iter()
            .filter(|(_, c)| c.alive)
            .map(|(id, _)| *id)
            .collect();
        alive.sort();
        if alive.is_empty() {
            return;
        }
        let conn = alive[self.rng.random_range(0..alive.len())];
        let Some(sim) = self.conns.get_mut(&conn) else {
            return;
        };
        sim.bad_handshake = true;
        let end = if self.rng.random_bool(0.5) {
            sim.dialer
        } else {
            sim.acceptor
        };
        self.log(&format!("fault: the sync task of {conn:?} at n{end} fails"));
        self.kill(conn, Some(end));
    }

    /// Someone not in the configuration connects to `node` and leaves again.
    fn stranger_connects(&mut self, node: usize) {
        if !self.usable(node) {
            return;
        }
        let peer = self.fresh_key(node);
        let conn = ConnId(self.next_conn);
        self.next_conn += 1;
        self.conns.insert(
            conn,
            SimConn {
                dialer: node,
                acceptor: node,
                alive: true,
                born: self.now,
                refused: false,
                bad_handshake: false,
            },
        );
        self.log(&format!("fault: a stranger connects to n{node}"));
        self.nodes[node].handshakes += 1;
        // Some handshakes are slow: the connection is accepted long after it was made.
        let delay = if self.rng.random_bool(0.3) {
            secs(self.rng.random_range(0..30))
        } else {
            self.jitter(200)
        };
        self.deliver_later(node, delay, Event::Incoming { peer, conn });
        let stay = secs(self.rng.random_range(0..20)) + self.jitter(500);
        self.at(stay, Msg::Kill { conn });
    }

    fn stall_conns_of(&mut self, node: usize) {
        let mine: Vec<ConnId> = self
            .conns
            .iter()
            .filter(|(_, c)| c.alive && (c.dialer == node || c.acceptor == node))
            .map(|(id, _)| *id)
            .collect();
        let mut mine = mine;
        mine.sort();
        for conn in mine {
            let at = STALL + self.jitter(2000);
            self.at(at, Msg::Kill { conn });
        }
    }

    /// `from` is told to connect to `to`, whose current id it is given.
    fn tell(&mut self, from: usize, to: usize) {
        let key = self.nodes[to].key;
        if from == to
            || !self.nodes[from].up
            || self.nodes[from].told.iter().any(|(slot, _)| *slot == to)
        {
            return;
        }
        self.log(&format!("fault: n{from} is told to connect to n{to}"));
        self.nodes[from].told.push((to, key));
        let delay = if self.rng.random_bool(0.5) {
            ms(100)
        } else {
            self.jitter(200)
        };
        self.deliver_later(from, delay, initial_connect(key));
    }

    // ---- the loop ----

    fn handle(&mut self, msg: Msg) {
        match msg {
            Msg::Deliver { node, epoch, event } => {
                let n = &self.nodes[node];
                if n.epoch != epoch || !n.up {
                    return;
                }
                self.feed(node, event);
            }
            Msg::Tick { node, epoch } => {
                let n = &self.nodes[node];
                if n.epoch != epoch || !n.up {
                    return;
                }
                let relay_connected = self.relay_connected(node);
                let event = Event::Tick {
                    network_up: n.network_up,
                    relay_connected,
                    tunnels_live: false,
                    handshakes_pending: n.handshakes > 0,
                };
                self.at(TICK, Msg::Tick { node, epoch });
                self.feed(node, event);
            }
            Msg::TaskEnds { node, epoch, conn } => {
                if self.nodes[node].epoch == epoch {
                    self.task_ends(node, conn);
                }
            }
            Msg::Kill { conn } => self.kill(conn, None),
            Msg::Start { node } => {
                if !self.nodes[node].exited {
                    self.log(&format!("n{node} starts"));
                    self.start(node);
                }
            }
            Msg::NetworkUp { node } => {
                self.log(&format!("n{node} network returns"));
                let delay = self.jitter(SELF_HEAL.as_millis() as u64 / 20 * 20);
                let n = &mut self.nodes[node];
                n.network_up = true;
                n.relay_ready_at = self.now + delay.min(SELF_HEAL);
            }
            Msg::RelayUp { node } => {
                self.log(&format!("n{node} relay returns"));
                let delay = self.jitter(SELF_HEAL.as_millis() as u64 / 20 * 20);
                let n = &mut self.nodes[node];
                n.relay_up = true;
                n.relay_ready_at = self.now + delay.min(SELF_HEAL);
            }
            Msg::Unblock { from, to } => {
                self.log(&format!("n{from} can dial n{to} again"));
                self.blocked.remove(&(from, to));
            }
            Msg::Heal { a, b } => {
                self.log(&format!("n{a} and n{b} are connected again"));
                self.partitions.remove(&(a, b));
            }
        }
    }

    fn step(&mut self) -> bool {
        let Some((&key, _)) = self.queue.first_key_value() else {
            return false;
        };
        let Some(msg) = self.queue.remove(&key) else {
            return false;
        };
        self.now = key.0;
        self.handle(msg);
        true
    }

    fn run_until(&mut self, end: Duration) {
        while self.violation.is_none()
            && self
                .queue
                .first_key_value()
                .is_some_and(|((at, _), _)| *at <= end)
        {
            self.step();
        }
        self.now = self.now.max(end);
    }

    // ---- oracles ----

    /// A reconnect request or dial result of an outdated attempt chain must change nothing.
    fn is_stale(&self, node: usize, event: &Event) -> bool {
        let links = &self.nodes[node].links;
        match event {
            Event::Connect {
                peer,
                generation: Some(generation),
                ..
            } => links.generation(*peer) != Some(*generation),
            Event::DialDone { attempt, .. } => {
                links.generation(attempt.peer) != Some(attempt.generation)
            }
            _ => false,
        }
    }

    /// The world's tasks and the machine's live connections agree, one task per peer.
    fn check_tasks(&mut self, node: usize) {
        let n = &self.nodes[node];
        if !n.up {
            return;
        }
        let mut peers = HashSet::new();
        for (conn, task) in &n.tasks {
            if !peers.insert(task.peer) {
                let what = format!("two sync tasks for one peer at n{node}");
                self.fail(what);
                return;
            }
            if n.links.live_conn(task.peer) != Some(*conn) {
                let what = format!("n{node} runs a sync task that its state does not know");
                self.fail(what);
                return;
            }
        }
        for node_peer in self.nodes.iter().map(|m| m.key) {
            if let Some(conn) = n.links.live_conn(node_peer)
                && !n.tasks.contains_key(&conn)
            {
                let what = format!("n{node} thinks a connection is live that has no sync task");
                self.fail(what);
                return;
            }
        }
    }

    /// Endpoint refreshes: never while there is no network or something is live, at most five per
    /// outage, and within 18 s after the network returns while disconnected.
    fn check_before_tick(
        &mut self,
        node: usize,
        network_up: bool,
        relay_connected: bool,
        handshakes_pending: bool,
    ) {
        let now = self.now;
        let n = &mut self.nodes[node];
        let live = relay_connected || !n.tasks.is_empty();
        if network_up && !n.network_was_up {
            n.restored_at = Some(now);
            n.restorations_since_live += 1;
        }
        n.network_was_up = network_up;
        if live {
            n.refreshes_since_live = 0;
            n.restorations_since_live = 0;
        }
        if !network_up || live || handshakes_pending {
            n.restored_at = None;
        }
    }

    fn check_after_tick(
        &mut self,
        node: usize,
        effects: &[Effect],
        relay_connected: bool,
        handshakes_pending: bool,
    ) {
        let now = self.now;
        let n = &self.nodes[node];
        let refreshed = effects.iter().any(|e| matches!(e, Effect::RefreshEndpoint));
        if refreshed
            && (!n.network_was_up || relay_connected || handshakes_pending || !n.tasks.is_empty())
        {
            self.fail(format!(
                "n{node} refreshed its endpoint with no network, a connected relay, a handshake or a live peer"
            ));
            return;
        }
        if let Some(at) = n.restored_at
            && !refreshed
            && now.saturating_sub(at) > secs(18)
            && n.links.had_peer()
        {
            self.fail(format!(
                "n{node} stayed disconnected {:?} after its network returned and did not refresh its endpoint",
                now.saturating_sub(at)
            ));
        }
    }

    /// Each initial connect is answered exactly once: at once if a connection to the peer is
    /// live, otherwise when its dial ends (with success if the dial worked or was superseded).
    fn check_answers(&mut self, event: &Event, stale: bool, effects: &[Effect]) {
        let answers: Vec<bool> = effects
            .iter()
            .filter_map(|e| match e {
                Effect::Answer { ok } => Some(*ok),
                _ => None,
            })
            .collect();
        let dials = effects
            .iter()
            .any(|e| matches!(e, Effect::Dial { initial: true, .. }));
        let wrong = match event {
            Event::Connect { initial: true, .. } => match answers[..] {
                [] => !dials,
                [ok] => dials || !ok,
                _ => true,
            },
            Event::DialDone { attempt, conn } if attempt.initial => {
                answers != [stale || conn.is_some()]
            }
            _ => !answers.is_empty(),
        };
        if wrong {
            self.fail(format!(
                "{event:?} was answered {answers:?} (dials: {dials}): {effects:?}"
            ));
        }
    }

    /// Long after the last fault, no daemon keeps a record of past connections.
    fn check_forgotten(&mut self) {
        for (node, n) in self.nodes.iter().enumerate() {
            if n.up && n.links.n_recent() > 0 {
                let what = format!("n{node} still remembers recent connections after settling");
                self.fail(what);
                return;
            }
        }
    }

    /// Daemons told to connect (and both up) that must end up joined.
    fn required_pairs(&self) -> Vec<(usize, usize)> {
        let mut pairs = vec![];
        for a in 0..self.nodes.len() {
            for b in a + 1..self.nodes.len() {
                let told = |from: usize, to: usize| {
                    !self.blocked.contains(&(from, to))
                        && self.nodes[from]
                            .told
                            .iter()
                            .any(|(slot, key)| *slot == to && *key == self.nodes[to].key)
                };
                let (na, nb) = (&self.nodes[a], &self.nodes[b]);
                let alive = na.up && !na.exited && nb.up && !nb.exited;
                if alive && (told(a, b) || told(b, a)) {
                    pairs.push((a, b));
                }
            }
        }
        pairs
    }

    fn check_settled(&mut self) {
        let pairs = self.required_pairs();
        let mut ids: Vec<ConnId> = self
            .conns
            .iter()
            .filter(|(_, c)| c.alive)
            .map(|(id, _)| *id)
            .collect();
        ids.sort();
        for (a, b) in pairs {
            let between: Vec<ConnId> = ids
                .iter()
                .copied()
                .filter(|id| {
                    let c = &self.conns[id];
                    (c.dialer.min(c.acceptor), c.dialer.max(c.acceptor)) == (a, b)
                })
                .collect();
            let (ka, kb) = (self.nodes[a].key, self.nodes[b].key);
            let ok = match between[..] {
                [conn] => {
                    let live = |n: usize, peer: PublicKey| {
                        self.nodes[n].links.live_conn(peer) == Some(conn)
                            && self.nodes[n].tasks.get(&conn).is_some_and(|t| !t.ended)
                    };
                    live(a, kb) && live(b, ka)
                }
                _ => false,
            };
            if !ok {
                let what = format!(
                    "n{a} and n{b} were told to connect but have connections {between:?}; n{a} lives {:?}, n{b} lives {:?}",
                    self.nodes[a].links.live_conn(kb),
                    self.nodes[b].links.live_conn(ka)
                );
                self.fail(what);
                return;
            }
        }
        // no connection is left half open, and no pair has two
        let mut per_pair: HashMap<(usize, usize), usize> = HashMap::new();
        for id in &ids {
            let c = &self.conns[id];
            let pair = (c.dialer.min(c.acceptor), c.dialer.max(c.acceptor));
            *per_pair.entry(pair).or_default() += 1;
            for end in [c.dialer, c.acceptor] {
                if self.nodes[end].tasks.get(id).is_none_or(|t| t.ended) {
                    let what =
                        format!("connection {id:?} is alive but n{end} has no sync task on it");
                    self.fail(what);
                    return;
                }
            }
        }
        if let Some((pair, n)) = per_pair.iter().find(|(_, n)| **n > 1) {
            self.fail(format!("{n} live connections between {pair:?}"));
            return;
        }
        for (node, n) in self.nodes.iter().enumerate() {
            for conn in n.tasks.keys() {
                if self.conns.get(conn).is_none_or(|c| !c.alive) {
                    let what = format!("n{node} still runs a task on the dead connection {conn:?}");
                    self.fail(what);
                    return;
                }
            }
        }
    }
}

fn initial_connect(peer: PublicKey) -> Event {
    Event::Connect {
        peer,
        previous_attempts: 0,
        generation: None,
        initial: true,
    }
}

/// What a seed checked at the end.
#[derive(Default)]
struct Stats {
    /// Pairs that were told to connect and had to be joined.
    pairs: usize,
    /// Daemons that quit, which drops their pairs from the check.
    exits: usize,
}

/// Runs one seed: random faults for a while, then quiet. `Err` holds the violation and a trace.
fn run_seed(seed: u64, n: usize, fault_steps: usize, verbose: bool) -> Result<Stats, String> {
    let mut world = World::new(seed, n, verbose);
    for from in 0..n {
        for to in 0..n {
            if world.rng.random_bool(0.6) {
                world.tell(from, to);
            }
        }
    }
    if world.nodes.iter().all(|node| node.told.is_empty()) {
        world.tell(0, 1);
    }
    for _ in 0..fault_steps {
        let wait = secs(world.rng.random_range(0..6)) + world.jitter(500);
        let end = world.now + wait;
        world.run_until(end);
        if world.violation.is_some() {
            break;
        }
        world.inject_fault();
    }
    world.faults = false;
    // Whoever quit is started again by its user, with the peers' current ids, until all stay.
    for round in 0..4 {
        let settled = world.now + SETTLE;
        world.run_until(settled);
        let keys: Vec<PublicKey> = world.nodes.iter().map(|node| node.key).collect();
        let mut restarted = false;
        for node in 0..n {
            if round < 3 && world.nodes[node].exited {
                restarted = true;
                world.nodes[node].exited = false;
                for (slot, key) in &mut world.nodes[node].told {
                    *key = keys[*slot];
                }
                let after = world.jitter(1000);
                world.at(after, Msg::Start { node });
            }
        }
        if !restarted || world.violation.is_some() {
            break;
        }
    }
    let pairs = world.required_pairs().len();
    if world.violation.is_none() {
        world.check_settled();
        world.check_forgotten();
    }
    // the connections stay as they are
    let before: Vec<_> = world
        .conns
        .iter()
        .filter(|(_, c)| c.alive)
        .map(|(i, _)| *i)
        .collect();
    let later = world.now + STABLE_FOR;
    world.run_until(later);
    let after: Vec<_> = world
        .conns
        .iter()
        .filter(|(_, c)| c.alive)
        .map(|(i, _)| *i)
        .collect();
    let mut b = before;
    let mut a = after;
    b.sort();
    a.sort();
    if world.violation.is_none() && a != b {
        world.fail(format!(
            "connections changed after settling: {b:?} -> {a:?}"
        ));
    }
    if world.violation.is_none() {
        world.check_settled();
    }
    match world.violation.take() {
        None => Ok(Stats {
            pairs,
            exits: world.exits,
        }),
        Some(what) => {
            let tail = world.trace.len().saturating_sub(150);
            Err(format!(
                "seed {seed}, {n} daemons: {what}\n{}",
                world.trace[tail..].join("\n")
            ))
        }
    }
}

/// Without faults, every told pair connects with one dial per told direction: the tie-break
/// settles simultaneous mutual dials at once.
fn run_quiet_seed(seed: u64, n: usize, verbose: bool) -> Result<(), String> {
    let mut world = World::new(seed, n, verbose);
    world.calm = true;
    let mut told = 0;
    for from in 0..n {
        for to in 0..n {
            if from != to && world.rng.random_bool(0.7) {
                world.tell(from, to);
                told += 1;
            }
        }
    }
    let end = world.now + secs(60);
    world.run_until(end);
    if world.violation.is_none() {
        world.check_settled();
    }
    if world.violation.is_none() && world.dials > told {
        world.fail(format!(
            "{} dials for {told} told directions, without any fault",
            world.dials
        ));
    }
    match world.violation.take() {
        None => Ok(()),
        Some(what) => {
            let tail = world.trace.len().saturating_sub(150);
            Err(format!(
                "quiet seed {seed}, {n} daemons: {what}\n{}",
                world.trace[tail..].join("\n")
            ))
        }
    }
}

fn seed_count(default: u64) -> u64 {
    std::env::var("LINKS_SEEDS")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(default)
}

fn run_seeds(n: usize, default: u64, steps: usize) {
    let mut failures = vec![];
    let seeds = seed_count(default);
    let (mut with_pairs, mut exits) = (0, 0);
    for seed in 0..seeds {
        match run_seed(seed, n, steps, false) {
            Ok(stats) => {
                with_pairs += usize::from(stats.pairs > 0);
                exits += stats.exits;
            }
            Err(what) => {
                failures.push(what);
                if failures.len() == 3 {
                    break;
                }
            }
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n=====\n"));
    // Quitting daemons must not hollow out the check: most seeds still join a pair.
    println!("{n} daemons: {with_pairs} of {seeds} seeds joined pairs, {exits} daemons quit");
    assert!(
        with_pairs * 100
            >= usize::try_from(seeds).unwrap_or(usize::MAX) * MIN_SEEDS_WITH_PAIRS_PERCENT,
        "only {with_pairs} of {seeds} seeds had a pair to join ({exits} daemons quit)"
    );
}

#[test]
fn random_faults_leave_two_daemons_joined() {
    run_seeds(2, 800, 25);
}

#[test]
fn random_faults_leave_three_daemons_joined() {
    run_seeds(3, 600, 35);
}

#[test]
fn random_faults_leave_four_daemons_joined() {
    run_seeds(4, 400, 45);
}

#[test]
fn simultaneous_mutual_dials_connect_at_once() {
    for n in 2..=4 {
        for seed in 0..seed_count(500) {
            if let Err(what) = run_quiet_seed(seed, n, false) {
                panic!("{what}");
            }
        }
    }
}

#[test]
fn single_seed_debug() {
    let Some(seed) = std::env::var("LINKS_SEED")
        .ok()
        .and_then(|s| s.parse().ok())
    else {
        return;
    };
    let n = std::env::var("LINKS_NODES")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(3);
    let steps = std::env::var("LINKS_STEPS")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(35);
    if let Err(what) = run_seed(seed, n, steps, true) {
        panic!("{what}");
    }
}
