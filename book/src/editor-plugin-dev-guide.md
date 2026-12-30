<!--
SPDX-FileCopyrightText: 2024 blinry <mail@blinry.org>
SPDX-FileCopyrightText: 2024 zormit <nt4u@kpvn.de>

SPDX-License-Identifier: CC-BY-SA-4.0
-->

# Editor plugin development guide
(authored by agents unless marked 🧑)

Other plugins have made most mistakes already: [read which](https://github.com/SichangHe/TeamTypeV/blob/main/docs/past-problems/changing-a-plugin.md).

This document describes the protocol between the TeamTypeV daemon and the text editors.
It should contain everything you need to implement a plugin for a new editor!

## How to connect to the daemon

TeamTypeV consists of two parts: The daemon and editor plugins.

The daemon takes care of synchronization with other peers.
An editor, on the other hand, has to communicate with the daemon to send it changes made to the file by the user, as well as changes of cursor positions.
The daemon will send other people's changes and cursor positions back to the editor.

To make this as easy as possible for your plugin, we're using the same protocol as the [Language Server Protocol](https://microsoft.github.io/language-server-protocol/overviews/lsp/overview/): [JSON-RPC](https://www.jsonrpc.org/specification).
So if your editor plugin system allows connecting to an LSP, you'll hopefully can re-use the component opening a JSON-RPC connection.

The editor plugin will need to spawn the command `teamtypev client` (which is our helper tool to connect to a running TeamTypeV daemon), and speak JSON-RPC (with Content-Length headers) with the standard input/output of that process.
Think of `teamtypev client` as the LSP Server when looking at it from the editor's perspective.

`teamtypev client` passes on the daemon's protocol, described below.
`teamtypev client --session` instead keeps unanswered edits and reconnects itself; the plugin then speaks the much smaller protocol of [`docs/editor-session.md`](https://github.com/SichangHe/TeamTypeV/blob/main/docs/editor-session.md), as the Emacs plugin does. A plugin that keeps its own session and lost its connection saves with `teamtypev save` and the file's path (see its `--help`) instead of writing the file itself.

## File ownership

A file is *owned* by the editors that sent an "open" message for it, until each of them sends "close".
The daemon sends edits only to those editors, and accepts edits and saves only from them.

The daemon is the only one that writes a shared file to disk, also while editors have it open.
An editor must never write it itself; it sends "save" instead.
Changes that other programs make to the file reach the editor as ordinary edits from the daemon.

## Editor revision and daemon revision

For each open file, editors store two integers:

- The *editor revision* describes how many changes the user has made to the file.
  It needs to be incremented after each edit made by the user.
- The *daemon revision* describes how many changes the editor received from the daemon.
  It needs to be incremented after receiving an edit from the daemon.

## How the editor recognizes TeamTypeV-enabled directories

Similar how Git repositories have a `.git` directory at the top level, TeamTypeV-enabled directories have an `.teamtypev` directory at the top level.
The editor must only send messages for files inside TeamTypeV-enabled directories.

## The daemon-editor protocol

Here's the nitty-gritty details of what messages the daemon and the editor use to talk to each other.

### Basic data types

The protocol uses a couple of basic data types (we're using the same syntax to specify them as the [LSP specification](https://microsoft.github.io/language-server-protocol/specifications/lsp/3.17/specification/):

- `DocumentUri = string`

    This is an absolute file URI, for example: `"file:///home/user/bla/fu.txt"`.

- `Position: {line: number, character: number}`

  A position inside a text document.
  Characters are counted in **Unicode characters** (as opposed to UTF-8 or UTF-16 byte counts).

- `Range: {start: Position, end: Position}`

  A range inside a text document.
  For cursor selections, the *end* is the part of the selection where the active/movable end of the selection is.

- `Delta: {range: Range, replacement: string}[]`

  A complex text manipulation, similar to LSP's [`TextEdit[]`](https://microsoft.github.io/language-server-protocol/specifications/lsp/3.17/specification/#textEditArray).
  Like in LSP, **all ranges refer to the starting content**, and must never overlap, see the linked LSP documentation.
  Only the daemon sends several operations in one `Delta`; the editor sends **at most one** (see `"edit"` below).

### Messages sent by the editor to the daemon

These should be sent as JSON-RPC requests, so that the daemon can send back errors.

#### `"daemonWriter" {namedEdits?: true}`

- Send this once after connecting. A daemon that writes shared files itself, as this protocol requires, answers with success.
  If the answer is an error, the daemon is too old: do not share any file with it.
- With `namedEdits: true`, a daemon that can name edits answers `{"namedEdits": 1}`. Only then use `session`, `n` and `"applied"` below: an older daemon ends the connection at `"applied"`.

#### `"open" {uri: DocumentUri, content: String, daemonWrites: true, session?: String, version?: {heads: [String], ahead?: [Delta]}}`

- Sent when the editor opens a document.
  The daemon will respond either with a success, or with an error describing why the file could not be opened (for example, because it is an ignored file, or if it's not part of the daemons shared project).
- When an open succeeds, the editor gets ownership of the file, and the daemon will start sending updates for it as they come in.
- The `content` parameter should be the editor's buffer content.
  If that content diverges from what the daemon thinks the content should be, it will send edits back.
- The editor has to initialize its editor revision and daemon revision for that document to 0.
- `daemonWrites` must be `true`: the plugin promises that it leaves writing the file to the daemon.
  Without it, or with `savesFile: true` from older versions of the protocol, the daemon refuses to open the file.

- `session` is a new random name for each `open`. It lets you ask which of its edits arrived, see `"applied"`.
- `version`, optional, says what `content` was made from: the `version` of an `"applied"` answer, without the first of its `ahead` edits that `content` already has. The daemon then sends what was typed since that version, instead of guessing it from 2 texts. If it does not have that version, or had another text then, it compares the texts as without it.

#### `"applied" {uri: DocumentUri, session: String, version?: true}`

- Ask this after a connection ended while an `edit` had no answer, before you open the file again. The answer `{"n": number | null, "version"?: {heads: [String], ahead: [Delta]}}` comes once those edits are saved.
- `n` is the last edit of that session that the daemon has. Open the file with your text just before edit `n + 1` as `content`: it includes the daemon's edits that you had received by then, which would otherwise go back as typed by the user. Without an edit `n + 1`, it is your present text, less what was typed and not sent yet. Then send only what was typed since. Sending an edit again that the daemon has would insert it twice.
- With `version: true` the answer has `version` too. It is saved together with `n`, and missing if the daemon cannot tell it. Your text after edit `n`, followed by the edits `ahead` in order, is the daemon's document at `heads`: all that the daemon has sent you since that edit.
- With `null` the daemon does not know the session, for example because it started anew: open the file from the last confirmed text.
- What `n` confirmed stays confirmed, also if this connection ends before the answer to the next `"open"`: the daemon may have forgotten the session by then, and answers `null`.
- After this question the daemon takes nothing more of that session, even if the old connection still had something on its way.

#### `"save" {uri: DocumentUri}`

- Sent when the user saves an open document. The daemon merges what other programs wrote to the file, writes the shared text to disk, and then answers.
- An error means that the file was not saved. Show it to the user.

#### `"close" {uri: DocumentUri}`

- Sent when the editor closes the file.
  It is no longer interested in receiving updates.

#### `"edit" {uri: DocumentUri, revision: number, delta: Delta, session?: String, n?: number}`

- Sent when the user edits an open document, or when the text editor makes a change to a text buffer content for any reason.
- **Pitfall:** Make sure to not send these messages when you incorporate a remote edit into the buffer content.
  You have to find a way to filter out the edits you cause as a plugin, for example, by setting a temporary ignore flag while the edit is being made, or by remembering which edits you perform, and checking against them when the editor notifies you of a buffer change.
- `delta` holds at most one operation; the daemon answers more with an error and forgets the file for this editor.
  Send a change at several places (several cursors, replace-all, a formatter) as one `edit` per place, each with ranges that fit the text the previous ones left (for example, from the end of the file to the start), and raise the editor revision for each.
- The answer comes once the edit is saved. While the daemon cannot save (for example on a full disk), it sends nothing but answers to `daemonWriter` and errors to `open` and `save`; the rest follows in its order once saving works. Set no time limit on requests.
- When the connection ends, open the file again from the last text that an answer or an edit of the daemon confirmed, and send what was typed since.
- The daemon disconnects an editor that does not read what it is sent.
- When the daemon answers an `edit` with an error, the editor is no longer in sync with it and has to `open` the file again.
- If the file was opened with a `session`, name it in each edit and number the edits `n` = 1, 2, 3 and so on. The daemon refuses one that is not the next.
- The `revision` is the last revision seen from the daemon.
  This means that this edit is *intended for* that daemon revision.
- After each user edit, the editor must increase its editor revision.

#### `"cursor" {uri: DocumentUri, ranges: Range[]}`

- Sends current cursor position/selection(s).
  Replaces the previous cursor ranges.

### Messages sent by the daemon to the editor

These should be sent as notifications, there is no need to reply to them.

#### `"edit" {uri: DocumentUri, revision: number, delta: Delta}`

- `revision` is the last revision the daemon has seen from the editor.
- If this is not the editor revision stored in the editor, the editor must ignore the edit.
  The daemon will send an updated version later: one edit for all that the editor does not have yet.
- After applying the received edit, the editor must increase its daemon revision.
- When inserted text ends with a newline and lands exactly at a cursor in column 0, move the cursor after it, so that it stays with its own line: otherwise what the user types next joins the inserted line. This holds for each cursor of the document, also in other windows, and for selection ends such as a mark; other inserts move cursors as usual.
  Do not count on the other side to avoid such inserts.

#### `"cursor" {userid: string, name?: string, uri: DocumentUri, ranges: Range[]}`

- The daemon sends this message when user's cursor positions or selections change, regardless of whether the file has been opened in the editor.
  The editor can use this information to display in which files other people work.

## Tools to help you develop and debug a new plugin

### Sending an example message to the daemon

To send messages to the daemon manually, you can try the following.
Assuming you can start the daemon in a testing directory as described in the [README](https://github.com/SichangHe/TeamTypeV#share-or-join), now we add some debugging output:
```bash
RUST_LOG=teamtypev=debug teamtypev --directory playground share
# Note for below: You will see some output like "Listening on UNIX socket: <dir>/.teamtypev/socket"
```
You can then start the client, in another terminal, but in the same directory:
```bash
teamtypev --directory playground client
```
This will already produce an output in the daemon which indicates that an Editor connected.
This happens because the client connects to the daemon's socket.
Killing it shows the opposite: "Editor disconnected".

Next, you could manually send some JSON-RPC.
We included a Python script to help you create messages in the correct format: Run it to see what an open message could look like:

```bash
python tools/dummy-jsonrpc.py playground/file
```

You can send it to the daemon like this:

```bash
python tools/dummy-jsonrpc.py playground/file | teamtypev --directory playground client
```

### Seeing what an existing TeamTypeV plugin sends

On the other hand, not running any daemon, you can see what the plugin "wants" to communicate as follows.
In the demon console (stop it), we now just plainly listen on the socket for incoming data:
```bash
# nc can only bind to existing sockets, so we'll drop potentially existing ones
rm <dir>/.teamtypev/socket; nc -lk -U <dir>/.teamtypev/socket
```

In the client console, start nvim on a file, move the cursor and edit something:
```bash
nvim playground/file
```

### Starting two local daemons

For testing purposes, it can be useful to simulate having two peers connecting to each other.

Do do that on a single machine, follow these steps:

1. Start one daemon regularly, we will call its directory the "first directory".
2. Create a new, empty directory for the second daemon.
3. Start the second daemon:
    - The directory should be the additional directory you created.
    - Use `teamtypev join <join code>`.
4. Connect an editor to the first daemon by opening a file in the first directory.
5. Connect an editor to the second daemon.
    - Example: `nvim directory2/file`

Things you type into the first editor should now appear in the second editor, and vice versa.
