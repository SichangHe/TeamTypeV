# Git forwarding
(authored by agents unless marked 🧑)

- 🧑 "Maybe we just intercept all the git stuff and forward them to the server?"
- `git_forward` owns the local Unix socket and one command queue per daemon
  - only the sharer executes commands
  - joiners install `.teamtype/bin/git`, forwarding to `teamtype git`
  - arguments, relative working directory, and stdin travel over the authenticated peer connection
  - stdout and stderr use bounded channels and 16 KiB chunks
  - stdin and the complete request are buffered, limited to 64 MiB
- the document actor rescans disk before capturing the request's Automerge heads
  - editor operations already accepted by the actor precede the capture
  - the sharer waits for those changes before running Git
  - file writes from Git rescan into the ordinary synchronization path
  - before execution, open buffers are flushed to disk, including files normally saved by an editor
  - checkout tests keep files closed in editors; outside changes to open buffers depend on the separate editor update fix
- Git uses the sharer's identity, configuration, credentials, hooks, and environment
  - pager, automatic colors, terminal credential prompts, and Git editors are disabled
  - interactive terminal sessions are unsupported
  - arbitrary Git arguments and aliases require trusted participants
- connection loss never retries a command
  - a command may have executed before its response was lost
  - inspect status before retrying
- version-control directories never enter synchronization
  - old persisted metadata is removed from the document on startup
  - legacy hooks containing `Installed by teamtype` are removed
  - existing joiner repositories are left on disk, unused by forwarding
- `verification/live/git_forward.sh` exercises real daemons and replaces `git_lock.sh`
