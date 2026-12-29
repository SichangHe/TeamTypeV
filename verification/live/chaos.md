# Interruptions at random
(authored by agents unless marked 🧑)

`chaos.py`: 3 to 8 people, each with a real daemon and headless Neovim, on one computer
- needs `nvim`, `python3`, internet for the public address server and relays, a built `teamtypev` in `TEAMTYPEV_BINARY`
- `python3 verification/live/chaos.py --work /tmp/chaos --seed 1 --rounds 5`, about 1 minute
    - the seed fixes the choices, not the timing: a failure may not repeat
    - on failure the folder stays: `events.log`, logs, files; `RUST_LOG=info,teamtypev=debug` for more
- each round
    - all add and delete unique lines: Neovim (2 files), `agent-edit` (4 files), `>>` from outside (2 files)
    - meanwhile 1 to 3 daemons are stopped, killed or frozen for up to 8 s; some editors restart too
    - then edits stop, and within 60 s all files and buffers must agree
- fails if a line is lost, doubled, back after its deletion, or cut by another line
    - a refused insertion must stay absent, a refused deletion leaves the original line required
    - an unconfirmed agent edit seen on disk counts as delivered
    - after agreement, every line seen and every deletion observed stays checked across editor restarts
    - an unconfirmed insertion never seen on disk may still be missing, including when Neovim quit offline
    - a line typed in Neovim must survive its daemon's death: Neovim sends it again
        - twice if the daemon was killed after saving it and before answering, some 0.1 ms: judged as a failure
- joiners start at once after the sharer, before its address is published
- not covered: other editors, edits inside a line, several computers, lost network (see `catchup.md`)

found with it, Dec 2026
- joining right after `share` failed for minutes: DNS servers remember that a name does not exist
- a line typed before the daemon answered `open` re-inserted the rest of the file; two such lines undid what others did between them
- lines typed while the daemon was away landed inside other lines: the catch-up matched single characters, in long sessions also after the first fix
- a daemon killed right after writing a file added its own change again, if another program then changed the file
- a joiner did not come back: another daemon had got the port of the sharer

last long run, Dec 24 2026, when Neovim still kept copies of unanswered text instead: 6 groups of 4 people, 45 rounds each: 543 interruptions, 40,372 lines, no failure
- 28% of the lines not judged, for the reasons above
- slowest agreement after edits stopped: 56 s
