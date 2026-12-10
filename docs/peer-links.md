peer connection bookkeeping (`crates/teamtype/src/peer/links.rs`)

pure core, thin shell
- `Links::step(now, Event) -> Vec<Effect>` decides everything about connections
  - no network, clock, task or randomness inside; `now` is a `Duration` the caller passes
  - one `Links` per daemon; owned by `EndpointActor` in `peer.rs`
- `EndpointActor` performs the effects
  - `Dial` spawns a connect with a deadline, reports `DialDone`
  - `Retry` sleeps, then sends `Connect` of the same generation
  - `StartSync` spawns the sync task and a supervisor that reports `SyncEnded` once, whatever ended the task
  - `AbortSync`, `Close`, `Answer` (reply to the first connect request), `ResetDns`, `RefreshEndpoint`, `WarnFlapping`
- connections are `ConnId`s; the shell maps them to real Iroh connections

state in `Links`
- `dialed`: peers we were told to connect to, with failure count and whether a dial is in flight
- `generations`: current attempt chain per peer; a `Connect` or `DialDone` of an older generation changes nothing
- `live`: the connection whose sync task runs, per peer, and the generation to redial when it ends
- `dialing`, `recent`, `recovery` (relay refresh backoff), `network_was_up`

rules
- one live connection per peer: a new one aborts the old, or is closed if a dial result arrives while one is live
- duplicates: the smaller id, told to connect and with a healthy dial, refuses the peer's incoming connection; it accepts after 3 failed dials
- a connection that ends within 5 s is redialed after 1 s, not at once (a refused connection would loop)
- telling a daemon to connect to a peer that connected first keeps their connection and redials when it ends
- the endpoint is refreshed only while nothing is live and no network is missing, at most 5 times per outage, and at once after the network returns

simulation (`peer/links_sim_tests.rs`)
- a world of 2 to 4 `Links` with a logical clock and seeded random delays
- faults: lost or stalled connections, restarts with the same or a new id, network and relay outages, partitions, one-way dial failures, late told-to-connect
- checked at every step
  - one sync task per peer, equal to the machine's live connection
  - an outdated attempt causes no effect
  - at most 3 dials per peer per second
  - no endpoint refresh without network or while live; at most 5 per outage; one within 18 s after the network returns
- checked after faults stop and timers fire
  - every pair that was told to connect and can dial has exactly one live connection with a sync task at each end, and it stays so
- `LINKS_SEEDS=n` seeds per test, `LINKS_SEED=s LINKS_NODES=n LINKS_STEPS=k` runs one seed and prints its trace
- not modelled: Iroh itself, the handshake and sync protocol, the tunnel
