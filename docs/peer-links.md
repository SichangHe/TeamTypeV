# Peer connections
(authored by agents unless marked 🧑)

Connection bookkeeping lives in `crates/teamtype/src/peer/links.rs`.

🧑 "cleanly separate IO from logic, have a large core made of pure functions and connect them with small surrounding IO/mutation code, then exploit the pure core for reproducibility e.g. simulation tests."

pure core, thin shell
- `Links::step(now, Event) -> Vec<Effect>` decides everything about connections
  - no network, clock, task or randomness inside; `now` is a `Duration` the caller passes
  - one `Links` per daemon; owned by `EndpointActor` in `peer.rs`
- `EndpointActor` performs the effects
  - `Dial` spawns a connect with a deadline, reports `DialDone`
  - `Retry` sleeps, then sends `Connect` of the same generation
  - `StartSync` spawns the sync task and a supervisor that reports `SyncEnded` with an `Outcome` once, whatever ended the task
  - `AbortSync`, `Close`, `Answer` (reply to the first connect request), `ResetDns`, `RefreshEndpoint`, `Lost`, `WarnFlapping`, `WarnSharedKey`
- connections are `ConnId`s; the shell maps them to real Iroh connections
- the shell never drops an effect silently
  - the dial address and the passphrase are kept by the shell per peer, from the first connect request, so `Dial`, `Retry` and `StartSync` cannot lack them
  - if something is missing anyway, the shell reports it as an event: a failed dial (`DialDone` without connection) or a sync task that ended (`SyncEnded` with `Crashed`), so the machine's state never keeps a connection nobody runs
- shutdown: when the document task is gone, a sync task ends quietly (`DocumentGone`) and `ConnectionManager::connect` returns an error instead of panicking

state in `Links`
- `dialed`: peers we were told to connect to, with failure count and whether a dial is in flight
- `generations`: current attempt chain per peer; a `Connect` or `DialDone` of an older generation changes nothing
- `live`: the connection whose sync task runs, per peer, and the generation to redial when it ends
- `dialing`, `recent`, `recovery` (relay refresh backoff), `network_was_up`, `losses`, `had_peer`

bounds (peers we were not told about, such as strangers who connect once, must not grow anything)
- `generations` only holds peers that are dialed or live; a stranger's entry goes when its connection ends
- `recent` (connection times per peer for the same-key warning) is pruned on every incoming connection and every tick, and empty entries are dropped
- `dialed` grows only with the peers the user configured
- the endpoint refresh is allowed once any peer connected or was dialed (`had_peer`), a flag, not a map's emptiness

rules
- one live connection per peer: a new one aborts the old, or is closed if a dial result arrives while one is live
- duplicates: the smaller id, told to connect and with a healthy dial, refuses the peer's incoming connection (closing it with a duplicate code); it accepts after 3 failed dials
- a connection that ends within 5 s is redialed after 1 s, not at once (a refused connection would loop)
- a loss is a connection that finished its handshake and then ended without being refused (`Outcome::Synced`)
  - it logs "lost, will keep trying to reconnect" and counts toward the same-key warning: 10 within a minute, once
  - a refused connection (the dialer sees the duplicate close code), a handshake that never finished (wrong passphrase, stalled start) and a crashed task are not losses
- telling a daemon to connect to a peer that connected first keeps their connection and redials when it ends
  - the answer is "ok" as soon as a connection exists, without a new dialer-side handshake; this is no weaker than before: an initial connect answers when the transport connected, before the passphrase handshake runs in the sync task, so a wrong passphrase was never reported by connect; it shows when the connection ends and the redial's handshake fails
  - it marks the peer as told, like any other told peer, so the smaller id refuses the peer's duplicate incoming connection until its own dial has failed 3 times
- the endpoint is refreshed only while nothing is live (no connection, no relay), no handshake is pending, and no network is missing, at most 5 times per outage, and at once after the network returns

simulation (`peer/links_sim_tests.rs`)
- a world of 2 to 4 `Links` with a logical clock and seeded random delays; the timeouts, retry counts and delays are the real constants
- the other end of a closed connection hears of it after a network delay, so a refused connection lives a few hundred milliseconds
- faults: lost or stalled connections, restarts with the same or a new id, network and relay outages, partitions, one-way dial failures, late told-to-connect, a sync task that fails its handshake while its connection is up, strangers that connect and leave
- daemons quit after the real number of failed initial connects; after the faults stop, the user starts each quit daemon again with the current ids, until none quits
- checked at every step
  - one sync task per peer, equal to the machine's live connection
  - an outdated attempt causes no effect
  - at most 12 dials per peer within 10 seconds (a refused connection redialed too early, with its end taking a few hundred milliseconds, exceeds that)
  - no endpoint refresh without network, while the relay is connected, while a handshake is pending, or while live; at most 5 per outage; one within 18 s after the network returns
  - every initial connect is answered exactly once, with success exactly when a connection exists or a newer attempt took over, and a failed answer has a failed dial behind it
  - the maps hold nothing for peers that are neither told nor live
  - the same-key and flapping warnings come only after 10 real losses or arrivals, as no two daemons share an id in the world
- checked after faults stop and timers fire
  - every pair that was told to connect and can dial has exactly one live connection with a sync task at each end, and it stays so
  - no daemon remembers recent connections
  - at least 80% of the seeds still have such a pair to check (quits and stale ids drop pairs), reported with the number of quits
- `LINKS_SEEDS=n` seeds per test, `LINKS_SEED=s LINKS_NODES=n LINKS_STEPS=k` runs one seed and prints its trace
- not modelled: Iroh itself, the sync protocol, the tunnel; two daemons that really share a key (the warnings are covered by scripted tests of the machine only)
