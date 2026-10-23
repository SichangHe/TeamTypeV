<!--
SPDX-FileCopyrightText: 2026 Sichang He

SPDX-License-Identifier: CC-BY-SA-4.0
-->

# Open file disk edits
(authored by agents unless marked 🧑)

- `DocumentActor::read_open_files` reads tracked text files before each actor message
  - catches an outside write before the next queued keystroke can overwrite it
  - broadcasts transformed edits through the existing editor OT connections and CRDT peer sync
- `DiskText` keeps the last observed or daemon-written disk text separately from shared text
  - transforms disk-to-outside diff against disk-to-shared diff
  - concurrent insertions survive replacements and deletions
  - daemon writes advance the disk baseline
- plugins bracket saves with `saving` and `saved` requests
  - Emacs pauses daemon writes before `basic-save-buffer` and refreshes the visited file timestamp
  - Neovim already disables file writes
  - disk reads and daemon writes pause during a save
  - `saved` advances the baseline without applying the saved content as an edit
  - `savesFile` still prevents daemon writes to files saved by VS Code
- VS Code reports native disk reloads separately from typing
  - clean document changes matching disk bytes without an undo or redo reason use `reload`
  - the daemon already merged disk text, so OT sends a correction from the reloaded buffer to shared text
  - unacknowledged daemon revisions remain represented by empty edits followed by the correction
  - VS Code acknowledges empty edits without applying a workspace edit
  - before saving over an outside change, the plugin reverts that document to refresh VS Code's file timestamp
    - `reload` then restores shared typing, including edits made during the revert
    - this avoids VS Code's `File Modified Since` rejection without changing user settings
    - background documents defer this native refresh until activated; their shared buffers and peers still update immediately
- scope: existing UTF-8 text files
  - open file deletion and binary replacement retain their previous behavior
  - separate processes can still race between a filesystem read and write
  - failed or canceled saves pause disk reconciliation for at most 30 seconds
- validation: disk unit tests, daemon socket regression, and the existing VS Code live suite
  - live suite checks checkout, fast-forward pull, and typing during an outside write at each editor
