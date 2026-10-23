# Catch-up regression checks
(authored by agents unless marked 🧑)

recovery
- `peer.rs`: heartbeat detects a stalled sync stream after six seconds without bytes
- reconnect attempts have a two-second deadline and reuse discovered remote addresses
  - every third attempt requests discovery again so cached addresses can change
- the endpoint actor checks relay health every two seconds
  - when no sync task remains and no home relay is connected, bind a fresh endpoint with the same identity
  - this clears relay dialing backoff at the sharer as well as at joiners
  - incoming handshakes run concurrently with the health check
  - the health check has priority over queued reconnect attempts
  - replacing an endpoint drops its pending handshakes
- disable UDP segmentation offload to avoid the repeated post-outage stalls observed with slirp4netns

soak
- run `SOAK_BINARY=/path/to/teamtype python3 verification/live/soak.py --work /tmp/catchup-run --duration-s 3600 --joiners 4 --seed 619`
- each peer uses a separate network namespace with default discovery and public relays
- agent edits run every second on all peers; the sharer's real Neovim plugin edits every two seconds
- seeded faults rotate ten one-second link drops, a 30-second outage, and a 90-second outage
  - restoration also replaces the default route
- catch-up measures delivery to every peer file of all accepted markers present at restoration
  - editing continues during measurement
  - polling every 200 ms; observations must be under `--catchup-limit-s`, default 10 seconds
- quiescent checks require identical files, all accepted markers, no duplicates, and sharer editor agreement
- `events.jsonl` retains fault timing, accepted/rejected edits, recovery times, checks, and process identities
- the daemon log reader permits lines up to 8 MiB
  - full document debug messages can exceed Python's default 64 KiB limit and block daemon output
  - prefer `RUST_LOG=info,teamtype::peer=debug,iroh=debug` for network diagnosis
- cleanup terminates only the harness's own process groups

long outages
- run `TEAMTYPE_BINARY=/path/to/teamtype python3 verification/live/sleep.py --modes network --durations 30 120 600 --repeats 2 --workers 2 --work /tmp/catchup-long`
- the recovered sleep harness uses a sharer and two joiners, each with real Neovim
  - one joiner's interface is dropped; the other peers keep editing
  - includes an edit just before disconnection and an offline edit
- recovery requires exact file and editor-buffer agreement with all expected lines once
  - after recovery, further edits from every peer must converge
  - a recovery of ten seconds or longer fails
- `--modes sleep` instead pauses a daemon and its editor with SIGSTOP
- results and expected lines remain in the selected evidence directory

limits
- simulated interface outages keep the IP address and slirp process
- successful runs establish measured recovery times in this environment, not a bound for arbitrary networks
- these checks exercise insertions in one shared file
- the soak measures file catch-up; editor agreement is checked at quiescence

acceptance
- `bash verification/live/catchup_checks.sh` builds the debug binary needed by the editor tests, then runs the workspace tests, clippy, and both required live scripts sequentially
- `CATCHUP_CHECK_LOG_DIR` selects retained logs; successful checks print nothing
