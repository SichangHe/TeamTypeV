<!--
SPDX-FileCopyrightText: 2026 Sichang He

SPDX-License-Identifier: CC-BY-SA-4.0
-->

# Open file disk edits
(authored by agents unless marked 🧑)

- `open.diskSync` negotiates outside-file reconciliation
  - new daemons reply `success:diskSync`; old daemons ignore the field and reply `success`
  - VS Code and Emacs send `saving`, `saved`, `saveAborted`, and VS Code's `reload` only after acknowledgment
  - Neovim advertises the capability and already disables native writes
  - an editor without the capability retains the previous ownership behavior
  - a legacy editor opening the same local path disables reconciliation for that opening
- `DocumentActor::read_open_files` checks metadata before actor messages and every 100 ms while files are tracked
  - unchanged modification time and size avoid content reads, shared-text copies, and writes
  - a changed stamp pauses daemon writes immediately
  - unchanged metadata for 300 ms permits a sandboxed UTF-8 read, checked against metadata again
  - save preparation requests for a settling file are queued by path
    - the actor keeps handling other messages; unrelated saves proceed immediately
    - the timer releases queued requests after that file settles
  - native reloads stay in editor-message order so later typing uses the correct buffer version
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
    - abort notifications release only that editor's save without changing the disk baseline
    - changed metadata starts settlement even during a pending save
      - a settled observation releases abandoned saves and propagates outside text before another save acknowledgment
  - matching completed saves refresh the metadata cache
  - daemon writes check the cached stamp before writing and advance the baseline afterward without rereading bytes
    - native editor save notifications skip content reads for unchanged verified metadata or a different byte length
      - changed metadata with matching length still verifies saved bytes
  - every completed observation retries writes, including unchanged outside content
    - closed files remain tracked until reconciliation finishes
    - closed unavailable files leave tracking after normal filesystem import
- VS Code serializes native saves and reports native disk reloads through OT
  - automatic saves wait for daemon reconciliation and queued OT messages
    - immediately before native save, restore the modification time VS Code last observed
    - native saves accept that timestamp and write the merged buffer normally
    - no revert, file replacement, focus change, selection restoration, or scroll restoration
    - failed saves restore the outside timestamp if no newer writer changed it
    - manual saves, legacy daemons, and unsupported disk encodings keep native behavior
  - disk text is cached by modification time, change time, size, and inode
    - unchanged files need only metadata reads
    - save preparation records the document version after pending OT messages
    - matching save completions refresh the cache from document text without disk reads
    - a newer document version requires reading saved bytes rather than claiming unsaved text
  - unsupported encodings and NUL-containing files keep ordinary native autosave without disk reconciliation
  - legacy daemons keep native autosave and the user's native save-conflict policy
  - OT restores shared typing after the native reload
    - pending daemon revisions become empty acknowledgments followed by a correction
    - VS Code advances its daemon revision for empty acknowledgments
  - completed saves report the saved version rather than newer buffer text
    - VS Code may incorporate changes made after the before-save hook; its earlier snapshot is insufficient
- Emacs save advice catches connection, timeout, path, and encoding errors
  - native saves proceed
  - successful save preparation refreshes the visited timestamp
  - saved text uses the buffer's file coding system, including CRLF
  - unwind protection reports errors and cancellation to the daemon
- limits
  - metadata-preserving rewrites with the same size and modification time are not detected
  - a writer that pauses more than the quiet interval can expose an intermediate version
  - independent filesystem writers cannot be made transactional with daemon writes
  - outside writers can race native saves, timestamp refreshes, or daemon writes
  - a perpetually changing file keeps its own save preparation pending; unrelated saves and actor messages continue
  - explicit native editor saves retain the editor's behavior on removed or binary files
- validation
  - disk unit tests and real daemon socket regressions
  - read-count instrumentation verifies no content reads for unchanged large open files
  - Emacs ERT tests exercise native file saves with connection failures and legacy capabilities
  - VS Code live tests use Neovim, Emacs, Git checkout and pull, real terminal keystrokes, undo, and a legacy protocol socket
