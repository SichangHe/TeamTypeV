# Editor identity
(authored by agents unless marked 🧑)

Before a change, read [what every plugin got wrong at least once](../docs/past-problems/changing-a-plugin.md).

- 🧑 "Treat us as a separate project."
- editor plugins discover `.teamtypev` roots and invoke `teamtypev client`
  - upstream `.teamtype` roots do not activate the default configurations
- Emacs loads `teamtypev.el` and registers `teamtypev` symbols and feature
- Neovim loads `teamtypev` modules and registers `Teamtypev*` commands
  - no upstream `teamtype` or `ethersync` aliases
- VS Code registers `SichangHe.teamtypev`, `teamtypev.*` settings and commands, and the `teamtypev` URI scheme
  - daemon cursor notifications wait in the existing edit queue
    - a cursor can reference a new line whose preceding edit is still being applied asynchronously
- a shared Emacs buffer stays shared when its major mode changes
    - its sharing variables are permanent; lock files and change tracking are set up again
- the text Emacs shares is the file's text, not the buffer's
    - CRs of CRLF line ends and the byte order mark are added to what is sent and taken out of what is applied
    - remote text that such a buffer cannot hold (a bare LF, a change of the byte order mark) turns it `utf-8-unix`, with the CRs visible
- a remote edit that cannot be applied is answered with an empty edit, and the daemon sends it again
    - read-only buffers take remote edits
    - the third failure in a row ends the sharing: the buffer is an ordinary one again, and saving tries to share it again
- an `edit` the daemon answers with an error means it forgot the file
    - reopen from the last acknowledged or received text, then send the difference to the buffer
    - a second error before any acknowledgement ends the sharing, as above
- `write-file` or a rename moves the session to the new file name
    - a new name outside every shared directory ends the sharing
- integration tests use `TEAMTYPEV_BINARY` to select the daemon
  - VS Code tests use `TEAMTYPEV_EMACS_BINARY` for native Emacs instead of Docker
- Only the session writes a shared file ([who writes](../docs/editor-session.md#who-writes-a-shared-file))
    - a save that fails asks whether to write it anyway; no leaves the buffer modified
    - a write-protected file is saved as Emacs saves any: it asks, then writes
    - a buffer that stopped being shared counts as known to its file what the daemon may still have had to
      write: the last 3 texts that the client was given, or the newest alone if the file held it then
    - once a patch's text is in the buffer, what fails after it (cursors, undo history) is only logged, and
      `applied` is said: else the text would count as typed
    - while a patch's text may be in the buffer unanswered, nothing is reported, as by `kill-emacs`, and
      leaving the apply by any way answers it
    - the save of a buffer whose client gave up removes the journal that it left, as the file then has its text
- A buffer's patches wait while `perform-replace` runs in it, or a minibuffer that was opened from it is
  active: both read positions as numbers and then wait for the user (`query-replace` its matches, a command
  given the region before it prompts). They are applied by a timer, so once the command has ended
    - other commands that read positions and then wait for a key without a minibuffer are not covered
    - many that waited are applied in slices of 0.2 s, so that Emacs answers keys in between; each patch is
      said to be applied once its text is in the buffer, and a command that must hold stops the rest. Each patch
      copies the whole text several times, so `gc-cons-threshold` is raised meanwhile
- An indirect buffer has copies of its base buffer's variables: the session reads only those of base buffers
- Undo takes back the user's own changes only.
    - Edits from others are applied outside `buffer-undo-list`, and the recorded positions move with them.
    - Where an edit from others touches recorded text, or lands where text was deleted, that undo group and all older ones are dropped.
    - An undo in a region that would change what others typed is refused: Emacs picks its changes by guesswork.
    - A switch of line ends or byte order mark drops the whole history.
