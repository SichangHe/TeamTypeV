// SPDX-FileCopyrightText: 2026 Sichang He
//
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

use super::links::{CONNECT_TIMEOUT, ConnId, Effect, Event, Links};

const TICK: Duration = Duration::from_secs(2);
const RETRY_CONNECT_TIMEOUT: Duration = Duration::from_secs(8);
/// Six seconds without incoming bytes close a connection.
const STALL: Duration = Duration::from_secs(6);
/// Relay setup after a network outage ends by itself within this long (about 16 s backoff).
const SELF_HEAL: Duration = Duration::from_secs(18);
const INITIAL_CONNECT_ATTEMPTS: usize = 5;
const INITIAL_CONNECT_RETRY_DELAY: Duration = Duration::from_secs(2);
/// Virtual time after the last fault in which everything must settle: a daemon that restarted
/// just before gives up on a dead id after five tries of 17 s.
const SETTLE: Duration = Duration::from_secs(240);
/// Dials of one daemon to one peer within one second.
const MAX_DIALS_PER_SECOND: usize = 3;
const STABLE_FOR: Duration = Duration::from_secs(30);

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
}

struct Task {
    peer: PublicKey,
    /// The connection is gone and the task has stopped; `Links` has not heard yet.
    ended: bool,
}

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

    fn log(&mut self, line: String) {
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

    /// Whether a dial from `a` to `b` works now.
    fn reachable(&self, a: usize, b: usize) -> bool {
        let usable = |n: &Node| {
            n.up && !n.exited && n.network_up && n.relay_up && self.now >= n.relay_ready_at
        };
        usable(&self.nodes[a])
            && usable(&self.nodes[b])
            && !self.partitions.contains(&(a.min(b), a.max(b)))
            && !self.blocked.contains(&(a, b))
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
            self.log(format!("n{node} <- {event:?}"));
        }
        let stale = self.is_stale(node, &event);
        let (initial_peer, tick) = match &event {
            Event::Connect {
                peer,
                initial: true,
                ..
            }
            | Event::DialDone {
                peer,
                initial: true,
                ..
            } => (Some(*peer), false),
            Event::Tick { .. } => (None, true),
            _ => (None, false),
        };
        if let Event::Tick {
            network_up,
            relay_connected,
            handshakes_pending,
            ..
        } = &event
        {
            self.check_before_tick(node, *network_up, *relay_connected, *handshakes_pending);
        }
        if let Event::Incoming { .. } = &event {
            self.nodes[node].handshakes -= 1;
        }
        let effects = self.nodes[node].links.step(self.now, event);
        if !effects.is_empty() {
            self.log(format!("n{node} -> {effects:?}"));
        }
        if stale
            && effects
                .iter()
                .any(|e| !matches!(e, Effect::Answer { .. } | Effect::Close { .. }))
        {
            self.fail(format!("an outdated attempt was acted upon: {effects:?}"));
        }
        if tick {
            self.check_after_tick(node, &effects);
        }
        for effect in effects {
            self.perform(node, effect, initial_peer);
        }
        self.check_tasks(node);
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
                if self.nodes[node].links.generation(peer) != Some(generation) {
                    self.fail(format!("dial of a stale generation {generation:?}"));
                }
                self.dials += 1;
                let times = self.nodes[node].dials.entry(peer).or_default();
                times.push(self.now);
                let burst = times.iter().filter(|at| self.now - **at < secs(1)).count();
                if burst > MAX_DIALS_PER_SECOND {
                    self.fail(format!(
                        "n{node} dialed {} {burst} times within a second",
                        self.name(peer)
                    ));
                }
                let timeout = if initial {
                    CONNECT_TIMEOUT
                } else {
                    RETRY_CONNECT_TIMEOUT
                };
                let target = self.slot_of(peer).filter(|&t| self.reachable(node, t));
                match target {
                    Some(target) => {
                        let id = ConnId(self.next_conn);
                        self.next_conn += 1;
                        self.conns.insert(
                            id,
                            SimConn {
                                dialer: node,
                                acceptor: target,
                                alive: true,
                            },
                        );
                        let rtt = if self.rng.random_bool(0.5) {
                            ms(100)
                        } else {
                            ms(20) + self.jitter(300)
                        };
                        let done = Event::DialDone {
                            peer,
                            previous_attempts,
                            generation,
                            initial,
                            conn: Some(id),
                        };
                        let lag = self.lag();
                        self.deliver_later(node, rtt + lag, done);
                        let dialer_key = self.nodes[node].key;
                        let lag = self.lag();
                        self.nodes[target].handshakes += 1;
                        self.deliver_later(
                            target,
                            rtt + lag,
                            Event::Incoming {
                                peer: dialer_key,
                                conn: id,
                            },
                        );
                    }
                    None => {
                        let after = if self.rng.random_bool(0.5) {
                            timeout
                        } else {
                            ms(30) + self.jitter(500)
                        };
                        let done = Event::DialDone {
                            peer,
                            previous_attempts,
                            generation,
                            initial,
                            conn: None,
                        };
                        self.deliver_later(node, after, done);
                    }
                }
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
                    self.schedule_task_end(node, conn);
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
                self.deliver_later(node, delay, Event::SyncEnded { peer, conn });
                self.kill(conn);
            }
            Effect::Close { conn } => self.kill(conn),
            Effect::Answer { ok } => {
                let Some(peer) = initial_peer else {
                    self.fail("an answer without a caller".into());
                    return;
                };
                if ok {
                    self.nodes[node].initial_failures.remove(&peer);
                } else {
                    let failures = self.nodes[node].initial_failures.entry(peer).or_default();
                    *failures += 1;
                    if *failures >= INITIAL_CONNECT_ATTEMPTS {
                        self.log(format!("n{node} gives up connecting and quits"));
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
            Effect::ResetDns | Effect::WarnFlapping { .. } => {}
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

    /// The connection is gone: its tasks notice shortly.
    fn kill(&mut self, conn: ConnId) {
        let Some(sim) = self.conns.get_mut(&conn) else {
            return;
        };
        if !sim.alive {
            return;
        }
        sim.alive = false;
        let ends = [sim.dialer, sim.acceptor];
        for node in ends {
            if self.nodes[node].tasks.get(&conn).is_some_and(|t| !t.ended) {
                self.schedule_task_end(node, conn);
            }
        }
    }

    fn schedule_task_end(&mut self, node: usize, conn: ConnId) {
        let delay = ms(5) + self.jitter(200);
        let epoch = self.nodes[node].epoch;
        self.at(delay, Msg::TaskEnds { node, epoch, conn });
    }

    /// The task stops and its supervisor reports the end to the actor.
    fn task_ends(&mut self, node: usize, conn: ConnId) {
        let Some(task) = self.nodes[node].tasks.get_mut(&conn) else {
            return;
        };
        if task.ended {
            return;
        }
        task.ended = true;
        let peer = task.peer;
        let delay = self.jitter(100);
        self.deliver_later(node, delay, Event::SyncEnded { peer, conn });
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
            self.kill(conn);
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
        match self.rng.random_range(0..18) {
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
                        self.log(format!("fault: connection {conn:?} lost"));
                        self.kill(conn);
                    } else {
                        let at = STALL + self.jitter(3000);
                        self.log(format!("fault: connection {conn:?} stalls"));
                        self.at(at, Msg::Kill { conn });
                    }
                }
            }
            7..=9 => {
                if self.nodes[node].up && !self.nodes[node].exited {
                    let new_id = self.rng.random_bool(0.3);
                    self.log(format!("fault: n{node} restarts (new id: {new_id})"));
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
                    self.log(format!("fault: n{node} loses the network for {down:?}"));
                    self.nodes[node].network_up = false;
                    self.stall_conns_of(node);
                    self.at(down, Msg::NetworkUp { node });
                }
            }
            12..=13 => {
                if self.nodes[node].relay_up {
                    let down = secs(self.rng.random_range(1..90));
                    self.log(format!("fault: n{node} loses the relay for {down:?}"));
                    self.nodes[node].relay_up = false;
                    self.stall_conns_of(node);
                    self.at(down, Msg::RelayUp { node });
                }
            }
            16..=17 => {
                // Dials from `node` to `other` fail while those from `other` work, as behind a NAT.
                let other = self.rng.random_range(0..n);
                if other != node && self.blocked.insert((node, other)) {
                    self.log(format!("fault: n{node} cannot dial n{other}"));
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
            _ => {
                let other = self.rng.random_range(0..n);
                if other != node {
                    let (a, b) = (node.min(other), node.max(other));
                    if self.partitions.insert((a, b)) {
                        self.log(format!("fault: n{a} and n{b} are partitioned"));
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
        self.log(format!("fault: n{from} is told to connect to n{to}"));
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
                let relay_connected = n.network_up && n.relay_up && self.now >= n.relay_ready_at;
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
            Msg::Kill { conn } => self.kill(conn),
            Msg::Start { node } => {
                if !self.nodes[node].exited {
                    self.log(format!("n{node} starts"));
                    self.start(node);
                }
            }
            Msg::NetworkUp { node } => {
                self.log(format!("n{node} network returns"));
                let delay = self.jitter(SELF_HEAL.as_millis() as u64 / 20 * 20);
                let n = &mut self.nodes[node];
                n.network_up = true;
                n.relay_ready_at = self.now + delay.min(SELF_HEAL);
            }
            Msg::RelayUp { node } => {
                self.log(format!("n{node} relay returns"));
                let delay = self.jitter(SELF_HEAL.as_millis() as u64 / 20 * 20);
                let n = &mut self.nodes[node];
                n.relay_up = true;
                n.relay_ready_at = self.now + delay.min(SELF_HEAL);
            }
            Msg::Unblock { from, to } => {
                self.log(format!("n{from} can dial n{to} again"));
                self.blocked.remove(&(from, to));
            }
            Msg::Heal { a, b } => {
                self.log(format!("n{a} and n{b} are connected again"));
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
            }
            | Event::DialDone {
                peer, generation, ..
            } => links.generation(*peer) != Some(*generation),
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

    fn check_after_tick(&mut self, node: usize, effects: &[Effect]) {
        let now = self.now;
        let n = &self.nodes[node];
        let refreshed = effects.iter().any(|e| matches!(e, Effect::RefreshEndpoint));
        if refreshed && (!n.network_was_up || !n.tasks.is_empty()) {
            self.fail(format!(
                "n{node} refreshed its endpoint with no network or a live peer"
            ));
            return;
        }
        if let Some(at) = n.restored_at
            && !refreshed
            && now - at > secs(18)
            && n.links.has_generations()
        {
            self.fail(format!(
                "n{node} stayed disconnected {:?} after its network returned and did not refresh its endpoint",
                now - at
            ));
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

/// Runs one seed: random faults for a while, then quiet. `Err` holds the violation and a trace.
fn run_seed(seed: u64, n: usize, fault_steps: usize, verbose: bool) -> Result<(), String> {
    let mut world = World::new(seed, n, verbose);
    for from in 0..n {
        for to in 0..n {
            if world.rng.random_bool(0.4) {
                world.tell(from, to);
            }
        }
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
    let settled = world.now + SETTLE;
    world.run_until(settled);
    if world.violation.is_none() {
        world.check_settled();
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
        None => Ok(()),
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
    for seed in 0..seed_count(default) {
        if let Err(what) = run_seed(seed, n, steps, false) {
            failures.push(what);
            if failures.len() == 3 {
                break;
            }
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n=====\n"));
}

#[test]
fn random_faults_leave_two_daemons_joined() {
    run_seeds(2, 300, 25);
}

#[test]
fn random_faults_leave_three_daemons_joined() {
    run_seeds(3, 200, 35);
}

#[test]
fn random_faults_leave_four_daemons_joined() {
    run_seeds(4, 100, 45);
}

#[test]
fn simultaneous_mutual_dials_connect_at_once() {
    for n in 2..=4 {
        for seed in 0..seed_count(300) {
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
