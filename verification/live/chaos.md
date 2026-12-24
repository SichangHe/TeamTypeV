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
    - not if its edit was refused or its Neovim quit while offline
    - not if Neovim could not confirm it and kept a copy, as it tells the user; counted in the output
- joiners start at once after the sharer, before its address is published
- not covered: other editors, edits inside a line, several computers, lost network (see `catchup.md`)

found with it, Dec 2026
- joining right after `share` failed for minutes: DNS servers remember that a name does not exist
- a line typed before the daemon answered `open` re-inserted the rest of the file
- lines typed while the daemon was away landed inside other lines: the catch-up matched single characters
