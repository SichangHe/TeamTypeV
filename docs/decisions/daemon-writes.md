# Daemon-owned editor saves
(authored by agents unless marked 🧑)

shared text has one writer: the daemon
- 🧑 "their save just tells teamtype to write"
- `daemonWriter` checks protocol support before an editor starts sharing
- `open.daemonWrites` opts into this contract
  - missing opt-in and legacy `savesFile: true` are rejected
  - update older plugins before sharing with the new daemon
- `save` only accepts files opened by the requesting connection
  - failed replacements return an error and leave the document actor available for retry
  - failed persistence prevents replacement
  - Git flushes propagate write errors before starting Git

editor buffers
- VS Code uses a `teamtypev:` filesystem provider
  - protocol messages still use `file:` URIs
  - native saves call the daemon and preserve VS Code's saved/undo state
  - unshared files and non-UTF-8 files retain normal file buffers
  - native handoff preserves observed clean text as the base for unsaved edits
    - unknown dirty baselines stay read-only for explicit reconciliation
    - clean reloads refresh the base after preparation
  - local events received during a remote edit are buffered until its application result is known
- Emacs intercepts shared saves with `write-contents-functions`
  - a synchronous save request preserves save errors
  - backups, autosave files, and automatic disk reloads are disabled for shared buffers
  - disk timestamps never trigger native conflict prompts for shared buffers
  - disconnects leave shared saves blocked

outside changes: [shared files and the store](../file-store.md)
- a changed file counts once it is quiet, and is merged from the saved base
  - outside changes pass through each editor's existing OT state
  - binary replacements invalidate editor text state until a fresh open
- a write is an atomic exchange, which keeps the old file; platforms without it reject writes

verification
- the VS Code suite also runs native Emacs with `TEAMTYPEV_EMACS_BINARY`
- both editors exercise outside writes, Git checkout, Git pull, typing, and saves
- Rust regressions cover a disk edit before watcher delivery and concurrent unflushed shared text
