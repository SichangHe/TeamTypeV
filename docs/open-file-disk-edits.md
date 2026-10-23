<!--
SPDX-FileCopyrightText: 2026 Sichang He

SPDX-License-Identifier: CC-BY-SA-4.0
-->

# Open file disk edits
(authored by agents unless marked 🧑)

- `open.diskSync` negotiates outside-file reconciliation
  - new daemons reply `success:diskSync`; old daemons ignore the field and reply `success`
  - VS Code and Emacs send `saving`, `saved`, and VS Code's `reload` only after acknowledgment
  - Neovim advertises the capability and already disables native writes
  - an editor without the capability retains the previous ownership behavior
  - a legacy editor opening the same local path disables reconciliation for that opening
- `DocumentActor::read_open_files` checks metadata before actor messages
  - unchanged modification time and size avoid content reads, shared-text copies, and writes
  - a changed stamp pauses daemon writes immediately
  - unchanged metadata for 300 ms permits a sandboxed UTF-8 read, checked against metadata again
  - saves and native reload requests wait up to 2 seconds for pending observations
  - deletion, unreadable bytes, invalid UTF-8, and NUL bytes keep writes paused
    - another metadata change retries observation
    - closing retains protection until the closed file can be scanned or removed
- `DiskText` stores disk text separately from shared text
  - transforms disk-to-outside changes over disk-to-shared typing
  - diffs above 64 KiB replace the differing middle using linear prefix and suffix scans
  - completed saves advance the baseline without applying the saved text as an edit
    - outstanding saves are counted separately for each editor
    - an unpaired completion updates the baseline without releasing another editor's save
    - failed saves expire after 30 seconds
  - matching completed saves refresh the metadata cache
  - daemon writes check the cached stamp before writing and advance the baseline afterward
  - reconciliation writes only after applying a shared-text change
- VS Code serializes native saves and reports native disk reloads through OT
  - a native revert refreshes VS Code's timestamp when an outside write would cause a save conflict
    - no focus command is issued
    - native model reloads retain the undo stack; selections and the visible range are restored
    - background documents defer timestamp refresh until active
  - OT restores shared typing after the native reload
    - pending daemon revisions become empty acknowledgments followed by a correction
    - VS Code advances its daemon revision for empty acknowledgments
  - completed saves report disk bytes
    - VS Code may incorporate changes made after the before-save hook; its earlier snapshot is insufficient
- Emacs save advice catches connection, timeout, path, and encoding errors
  - native saves proceed
  - successful save preparation refreshes the visited timestamp
  - saved text uses the buffer's file coding system, including CRLF
- limits
  - metadata-preserving rewrites with the same size and modification time are not detected
  - a writer that pauses more than the quiet interval can expose an intermediate version
  - independent filesystem writers cannot be made transactional with daemon writes
  - an outside write between VS Code's native save and its immediate saved-byte read can be absorbed as the completed save
  - explicit native editor saves retain the editor's behavior on removed or binary files
- validation
  - disk unit tests and real daemon socket regressions
  - read-count instrumentation verifies no content reads for unchanged large open files
  - Emacs ERT tests exercise native file saves with connection failures and legacy capabilities
  - VS Code live tests use Neovim, Emacs, Git checkout and pull, real terminal keystrokes, undo, and a legacy protocol socket
