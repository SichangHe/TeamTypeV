<!--
SPDX-FileCopyrightText: 2024 blinry <mail@blinry.org>
SPDX-FileCopyrightText: 2024 zormit <nt4u@kpvn.de>

SPDX-License-Identifier: CC-BY-SA-4.0
-->

# File ownership
(authored by agents unless marked 🧑)

Teamtype synchronizes edits immediately to each peer, and the receiving daemon will write changes to disk immediately.
This means that the concept of "saving a file" does not exist anymore when using Teamtype - everything is auto-saved.

Sometimes the peer has the file already open in an editor, sometimes not.
With current plugins and daemons, external changes to text files are shared even when the file is open in an editor.

## Daemon has ownership

The daemon has ownership of a file if it *is not open in an editor on that computer*.
In this case the daemon will pick up changes done by external tools.

## Editor has ownership

Changes made by Git, formatters, or other programs are merged into the shared document and sent to every editor and peer.
The daemon compares the new disk text with the previous disk text, then transforms that edit over unsaved shared edits so that typing is preserved.

An editor that saves files itself remains their only writer; the daemon does not also write them.
Before saving, the plugin sends a `saving` request and waits for acknowledgment.
After writing, it sends `saved` with the saved text, so that a subsequent outside write is compared with that version.
This lets the daemon recognize the editor's own save, including a delayed save of text older than the latest typing, without sharing it again.
The plugin requests this behavior through the `diskSync` capability on `open`.
The daemon acknowledges it in the response before the plugin uses the new save and reload messages.
Older versions fall back to editor ownership without the new messages or disk reconciliation.

The daemon waits for changed files to keep the same modification time and size for 300 milliseconds before sharing them.
During that wait, or after deletion, renaming, or replacement with non-UTF-8 bytes, it pauses writes to that path so that queued typing cannot overwrite the outside change.
An explicit native editor save remains under the editor's control.

VS Code may wait until you activate a background tab before saving it over an outside change.
Its shared buffer and other peers still receive the edit while the tab is in the background.
