// SPDX-FileCopyrightText: 2024 blinry <mail@blinry.org>
// SPDX-FileCopyrightText: 2024 zormit <nt4u@kpvn.de>
//
// SPDX-License-Identifier: AGPL-3.0-or-later

import * as vscode from "vscode"
import * as cp from "child_process"
import * as rpc from "vscode-jsonrpc/node"
import * as path from "path"
import * as fs from "fs"
var Mutex = require("async-mutex").Mutex

import {setCursor, getCursorInfo, drawCursors} from "./cursor"
import {fileKey} from "./fileKey"
import {Change, History} from "./history"
import {disposeStatus, join, offerRestart, resolveLocalCommand, restart, share, showStatus} from "./start"

function findMarkerDirectory(dir: string, marker: string) {
    if (fs.existsSync(path.join(dir, marker))) {
        return dir
    }

    const parentDir = path.resolve(dir, "..")

    // If we are at the root directory, stop the recursion.
    if (parentDir === dir) {
        return null
    }

    return findMarkerDirectory(parentDir, marker)
}

interface Position {
    line: number
    character: number
}

interface Range {
    start: Position
    end: Position
}

interface Delta {
    range: Range
    replacement: string
}

interface Edit {
    uri: string
    revision: number
    delta: Delta[]
}

interface Cursor {
    uri: string
    ranges: Range[]
}

interface CursorFromDaemon {
    userid: string
    name?: string
    uri: string
    ranges: Range[]
}

class Revision {
    daemon = 0
    editor = 0
}

interface Configuration {
    cmd: string[]
    rootMarkers: string[]
}

interface DocumentOTState {
    revision: Revision
    /** The text of the tab after the last change this state has seen. */
    text: string
    sync: SyncState
    /**
     * Set while `open` and the edits after it are not answered yet: `"first"` for a tab that is being
     * shared or reconnected, `"again"` for one opened again after the daemon refused an edit.
     */
    opening?: "first" | "again"
    /** Daemon edits in a row that could not be applied although nothing was typed meanwhile. */
    rejected?: number
}

/**
 * What a shared tab knows about the daemon's text, kept to rejoin after the daemon was down.
 * `acked` is the latest text that the tab is sure the daemon had too. A rejoin sends it as the
 * common base: the daemon's `open` answers with the diff from the base to its own text, and the
 * tab's edits since then go as one more edit, so both sides merge. A base that is too old repeats
 * text both sides have; one with edits the daemon never got makes the daemon delete them.
 */
interface SyncState {
    /** The text of the tab that the daemon is known to have seen. */
    acked: string
    /** How many edits were sent in this session. */
    sent: number
    /** The text of the tab right after each sent edit that no answer or accepted daemon edit covers yet. */
    unanswered: {count: number; text: string}[]
}

/** The tab starts with `base`, which it asks the daemon to treat as the text both have. */
function syncStart(base: string): SyncState {
    return {acked: base, sent: 0, unanswered: []}
}

/** The tab sent an edit that leaves it with `text`. Returns the number of the edit. */
function syncLocalEdit(sync: SyncState, text: string): number {
    sync.sent += 1
    sync.unanswered.push({count: sync.sent, text})
    return sync.sent
}

/**
 * The daemon answered edit number `count`, so it had processed that edit and every edit before it
 * (answers come in order) and its text was then the text right after that edit, plus what it did
 * not yet tell the tab. An answer that arrives after a daemon edit was accepted finds no snapshot:
 * that edit left nothing to learn.
 * Unavoidable gap: if the daemon dies after applying an edit and before answering, the tab cannot
 * know; a rejoin then inserts that edit's text a second time, as the daemon has it already.
 */
function syncAnswered(sync: SyncState, count: number) {
    const known = sync.unanswered.find((edit) => edit.count === count)
    if (known) sync.acked = known.text
    sync.unanswered = sync.unanswered.filter((edit) => edit.count > count)
}

/**
 * The tab accepted an edit of the daemon, which it makes only when its revision equals the number
 * of edits sent so far: the daemon had processed all of them. `text` is the tab right after it.
 */
function syncDaemonEdit(sync: SyncState, text: string) {
    sync.acked = text
    sync.unanswered = []
}

class Client {
    name: string
    ot_states: {[uri: string]: DocumentOTState} = {}
    process: cp.ChildProcess
    connection: rpc.MessageConnection
    directory: string
    cmd: string[]
    /** The process ended or never started, so nothing reaches the daemon through this client. */
    lost = false
    /**
     * Called once when the client is lost; requests of a lost client never settle on their own.
     * `unlessLost` adds one per wait and removes it when the wait is over, so nothing piles up.
     */
    lostCallbacks = new Set<() => void>()
    /** A client that only finds out whether a daemon runs: its failure is neither reported nor retried. */
    probing: boolean
    /** While lost with open files: the pending attempt to reconnect them, and the wait before the next one. */
    retryTimer: ReturnType<typeof setTimeout> | undefined
    retryDelayMs: number | undefined
    reconnecting: Promise<boolean> | undefined
    /** The probe of an attempt to reconnect that is running. */
    probe: Client | undefined

    constructor(name: string, cmd: string[], directory: string, probing = false) {
        this.name = name
        this.directory = directory
        this.cmd = cmd
        this.probing = probing

        cmd = resolveLocalCommand(cmd)
        this.process = cp.spawn(cmd[0], cmd.slice(1), {cwd: directory})

        this.process.on("error", (err) => {
            this.forget()
            if (this.probing) return
            vscode.window.showErrorMessage(
                `TeamTypeV could not run its program "${cmd[0]}": ${err.message}. Install TeamTypeV, or put the program's full path in the setting "teamtypev.configs", then reopen the file.`,
            )
        })

        this.process.on("exit", () => {
            if (deactivating || this.lost) {
                return
            }
            this.forget()
            if (this.probing) return
            showStatus(false, directory)
            offerRestart(directory).then((started) => {
                if (started) retryNow(directory)
            })
        })

        if (!this.process.stdout || !this.process.stdin) {
            die("Failed to spawn TeamTypeV client (no stdin/stdout)")
        }

        this.connection = rpc.createMessageConnection(
            new rpc.StreamMessageReader(this.process.stdout),
            new rpc.StreamMessageWriter(this.process.stdin),
        )

        this.connection.onNotification("edit", (edit: Edit) => processEditFromDaemon(this, fromDaemon(edit)))
        this.connection.onNotification("cursor", (cursor: CursorFromDaemon) =>
            mutex.runExclusive(() => processCursorFromDaemon(fromDaemon(cursor))),
        )

        // Start the connection
        this.connection.listen()
    }

    /**
     * Marks the client lost. One without open files holds nothing, so it is also dropped: a file
     * opened after TeamTypeV has started then gets a new connection. One with open files stays,
     * and tries to reconnect them.
     */
    private markLost() {
        this.lost = true
        const callbacks = [...this.lostCallbacks]
        this.lostCallbacks.clear()
        callbacks.forEach((callback) => callback())
    }

    private forget() {
        this.markLost()
        if (!hasTabs(this)) {
            clients = clients.filter((client) => client !== this)
        } else if (!this.probing) {
            scheduleRetry(this)
        }
    }

    /** Ends a client that is not wanted: a probe that found no daemon. */
    discard() {
        this.markLost()
        this.connection.dispose()
        this.process.kill()
    }
}

function hasTabs(client: Client): boolean {
    return Object.keys(client.ot_states).length > 0
}

let configurations: {[key: string]: Configuration} = {}
let clients: Client[] = []
let deactivating = false

// TODO: if we load from disk, this will also cause edits :-/
let t0 = Date.now()
const mutex = new Mutex()
interface PendingDocumentChange {
    event: vscode.TextDocumentChangeEvent
    content: string
    version: number
}

/** What the user did in each shared tab, for undo and redo. */
const histories = new WeakMap<vscode.TextDocument, History>()
/** The undo or redo being applied. */
let pendingStep: {document: vscode.TextDocument; kind: "undo" | "redo"; content: string; done: boolean} | null = null

let pendingRemote: {
    uri: string
    content: string
    version: number
    changes: PendingDocumentChange[]
} | null = null

const COPY_FIRST =
    "Copy any text of yours that the others lack, then close this tab without saving and reopen the file."
/** Far more than a passing failure needs, few enough to end a loop within seconds. */
const MAX_REJECTED = 5

const closeType = new rpc.RequestType<{uri: string}, string, void>("close")
const editType = new rpc.RequestType<Edit, string, void>("edit")
const cursorType = new rpc.NotificationType<Cursor>("cursor")

function protocolUri(document: vscode.TextDocument): string {
    return fileKey(document.uri.with({scheme: "file"}).toString())
}

/** A message of the daemon with its URI spelled as `protocolUri` spells it. */
function fromDaemon<T extends {uri: string}>(message: T): T {
    return {...message, uri: fileKey(message.uri)}
}

/**
 * For each shared tab, the text the daemon is known to have (`SyncState.acked`), kept across a
 * reload of the window, where VS Code brings the tab back with what was typed since. It is saved
 * whenever it changes, not when a tab stops being shared: the extension host can be killed at any
 * time. Too old, it can make text appear twice; newer than the daemon, it would delete text.
 */
let keptBases: vscode.Memento

function keepBase(uri: string, sync: SyncState) {
    if (keptBases.get(uri) !== sync.acked) keptBases.update(uri, sync.acked)
}

const sharedContents = new Map<string, Uint8Array>()
const opening = new Set<string>()
const nativeCleanContents = new WeakMap<vscode.TextDocument, string>()
const pendingNativeCleanContents = new WeakMap<vscode.TextDocument, string>()

function rememberNativeCleanContent(document: vscode.TextDocument) {
    if (document.uri.scheme === "file" && !document.isDirty) {
        nativeCleanContents.set(document, document.getText())
        pendingNativeCleanContents.delete(document)
    }
}

/** Content events can precede the dirty-state event for the same native edit. */
function rememberNativeChange(event: vscode.TextDocumentChangeEvent) {
    const document = event.document
    if (document.uri.scheme !== "file") return
    if (event.contentChanges.length) {
        const previous = pendingNativeCleanContents.get(document)
        if (previous !== undefined) nativeCleanContents.set(document, previous)
        pendingNativeCleanContents.delete(document)
        if (!document.isDirty && nativeCleanContents.has(document)) {
            pendingNativeCleanContents.set(document, document.getText())
        }
    } else if (document.isDirty) {
        pendingNativeCleanContents.delete(document)
    } else {
        rememberNativeCleanContent(document)
    }
}

// The plugin never saves a shared document by itself: a save runs the save participants (trimming
// whitespace, formatting) on text people are still typing. The daemon writes the file, and closing
// without saving takes nothing back, as `readFile` gives the tab its own text.
// 🧑 "their save just tells teamtype to write"
/** The daemon's answer to a save of a file it does not have open for this client. */
const NOT_SHARED = "File is not shared by this editor"

class SharedFileSystem implements vscode.FileSystemProvider {
    readonly onDidChangeFile = new vscode.EventEmitter<vscode.FileChangeEvent[]>().event
    watch() {
        return new vscode.Disposable(() => {})
    }
    stat(uri: vscode.Uri): vscode.FileStat {
        return {type: vscode.FileType.File, ctime: 0, mtime: 0, size: this.readFile(uri).byteLength}
    }
    readFile(uri: vscode.Uri): Uint8Array {
        const document = vscode.workspace.textDocuments.find((doc) => doc.uri.toString() === uri.toString())
        return (
            sharedContents.get(uri.toString()) ??
            (document ? Buffer.from(document.getText(), "utf8") : fs.readFileSync(uri.fsPath))
        )
    }
    async writeFile(uri: vscode.Uri): Promise<void> {
        const document = vscode.workspace.textDocuments.find((doc) => doc.uri.toString() === uri.toString())
        const refusal: {client?: Client; state?: DocumentOTState} = {}
        try {
            await mutex.runExclusive(async () => {
                const client = document && clientsForDocument(document)[0]
                if (!client || client.lost || client.process.exitCode !== null || client.process.signalCode !== null) {
                    throw vscode.FileSystemError.Unavailable("TeamTypeV daemon is disconnected")
                }
                const protocol = protocolUri(document!)
                let request: Promise<unknown>
                try {
                    request = client.connection.sendRequest("save", {uri: protocol})
                } catch {
                    connectionFailed(client)
                    throw vscode.FileSystemError.Unavailable("TeamTypeV daemon is disconnected")
                }
                const saved = await unlessLost(client, request).catch((error) => {
                    if (!isRefusal(error)) {
                        connectionFailed(client)
                        throw vscode.FileSystemError.Unavailable("TeamTypeV daemon is disconnected")
                    }
                    if (String(error).includes(NOT_SHARED)) {
                        refusal.client = client
                        refusal.state = client.ot_states[protocol]
                    }
                    throw error
                })
                if (!saved) throw vscode.FileSystemError.Unavailable("TeamTypeV daemon is disconnected")
            })
        } catch (error) {
            const {client, state} = refusal
            if (!client || !state) throw error
            // The daemon has forgotten the file: share it again. Only if that cannot be done is the save an error.
            const protocol = protocolUri(document!)
            await recover(client, protocol, state, NOT_SHARED)
            if (client.ot_states[protocol] === undefined || client.ot_states[protocol] === state) throw error
        }
    }
    readDirectory(): [string, vscode.FileType][] {
        return []
    }
    createDirectory(): never {
        throw vscode.FileSystemError.NoPermissions()
    }
    delete(): never {
        throw vscode.FileSystemError.NoPermissions()
    }
    rename(): never {
        throw vscode.FileSystemError.NoPermissions()
    }
}

function uriToFname(uri: string): string {
    const prefix = "file://"
    if (!uri.startsWith(prefix)) {
        console.error(`expected URI prefix for '${uri}'`)
    }
    return uri.slice(prefix.length)
}

// helpful: https://stackoverflow.com/a/54369605
function isHighSurrogate(codeUnit: number): boolean {
    return codeUnit >= 0xd800 && codeUnit <= 0xdbff
}

function isLowSurrogate(codeUnit: number): boolean {
    return codeUnit >= 0xdc00 && codeUnit <= 0xdfff
}

export function UTF16CodeUnitOffsetToCharOffset(utf16CodeUnitOffset: number, content: string): number {
    if (
        utf16CodeUnitOffset > content.length ||
        (utf16CodeUnitOffset > 0 &&
            utf16CodeUnitOffset < content.length &&
            isHighSurrogate(content.charCodeAt(utf16CodeUnitOffset - 1)) &&
            isLowSurrogate(content.charCodeAt(utf16CodeUnitOffset)))
    ) {
        throw new Error(
            `Could not convert UTF-16 code unit offset ${utf16CodeUnitOffset} to char offset in string '${content}'`,
        )
    }
    return [...content.slice(0, utf16CodeUnitOffset)].length
}

export function charOffsetToUTF16CodeUnitOffset(charOffset: number, content: string): number {
    let utf16Offset = 0
    let chars = [...content]
    if (charOffset > chars.length) {
        throw new Error(`Could not convert char offset ${charOffset} to UTF-16 code unit offset in string '${content}'`)
    }
    for (const char of [...content].slice(0, charOffset)) {
        utf16Offset += char.length
    }
    return utf16Offset
}

function vsCodeRangeToTeamtypevRange(content: string[], range: vscode.Range): Range {
    return {
        start: vsCodePositionToTeamtypevPosition(content, range.start),
        end: vsCodePositionToTeamtypevPosition(content, range.end),
    }
}

function vsCodePositionToTeamtypevPosition(content: string[], position: vscode.Position): Position {
    let lineText = content[position.line]
    return {
        line: position.line,
        character: UTF16CodeUnitOffsetToCharOffset(position.character, lineText),
    }
}

function teamtypevPositionToVSCodePosition(document: vscode.TextDocument, position: Position): vscode.Position {
    let lineText = document.lineAt(position.line).text
    return new vscode.Position(position.line, charOffsetToUTF16CodeUnitOffset(position.character, lineText))
}

function teamtypevRangeToVSCodeRange(document: vscode.TextDocument, range: Range): vscode.Range {
    return new vscode.Range(
        teamtypevPositionToVSCodePosition(document, range.start),
        teamtypevPositionToVSCodePosition(document, range.end),
    )
}

/**
 * The daemon counts the CR of a CRLF line break as a character of the line, so it can name the
 * position between the CR and the LF, which VS Code cannot.
 */
function insideLineBreakOf(document: vscode.TextDocument, position: Position): boolean {
    return (
        position.line + 1 < document.lineCount &&
        position.character === Array.from(document.lineAt(position.line).text).length + 1
    )
}

/**
 * The edits of `deltas` in a document where one of them starts or ends inside a line break: the
 * result of all of them as one replacement of the text that differs, which does not.
 */
function lineBreakSafeEdit(document: vscode.TextDocument, deltas: Delta[]): vscode.TextEdit {
    const chars = Array.from(document.getText())
    const lineStarts = [0]
    chars.forEach((char, i) => char === "\n" && lineStarts.push(i + 1))
    const offset = (p: Position) => {
        if (p.line >= lineStarts.length) throw new Error(`Line ${p.line} does not exist`)
        return lineStarts[p.line] + p.character
    }
    const changes = deltas.map((d, index) => ({
        start: offset(d.range.start),
        end: offset(d.range.end),
        text: Array.from(d.replacement),
        index,
    }))
    changes.sort((x, y) => y.start - x.start || y.end - x.end || y.index - x.index)
    const result = [...chars]
    for (const c of changes) result.splice(c.start, c.end - c.start, ...c.text)
    let from = 0
    while (from < chars.length && from < result.length && chars[from] === result[from]) from++
    let to = chars.length
    let resultTo = result.length
    while (to > from && resultTo > from && chars[to - 1] === result[resultTo - 1]) {
        to--
        resultTo--
    }
    while (insideLineBreak(chars, from) || insideLineBreak(result, from)) from--
    while (insideLineBreak(chars, to) || insideLineBreak(result, resultTo)) {
        to++
        resultTo++
    }
    const positionAt = (at: number) => {
        let line = lineStarts.length - 1
        while (lineStarts[line] > at) line--
        return new vscode.Position(line, chars.slice(lineStarts[line], at).join("").length)
    }
    return vscode.TextEdit.replace(
        new vscode.Range(positionAt(from), positionAt(to)),
        result.slice(from, resultTo).join(""),
    )
}

function teamtypevDeltasToVSCodeTextEdits(document: vscode.TextDocument, deltas: Delta[]): vscode.TextEdit[] {
    if (deltas.some((d) => insideLineBreakOf(document, d.range.start) || insideLineBreakOf(document, d.range.end))) {
        return [lineBreakSafeEdit(document, deltas)]
    }
    return deltas.map((delta) => {
        let range = teamtypevRangeToVSCodeRange(document, delta.range)
        return vscode.TextEdit.replace(range, delta.replacement)
    })
}

function vsCodeRangeToSelection(range: vscode.Range): vscode.Selection {
    let anchor = range.start
    let active = range.end
    return new vscode.Selection(anchor, active)
}

function openCurrentTextDocuments() {
    vscode.workspace.textDocuments.map(processUserOpen)
}

function documentForUri(uri: string): vscode.TextDocument | undefined {
    return vscode.workspace.textDocuments.find((doc) => doc.uri.scheme === "teamtypev" && protocolUri(doc) === uri)
}

// Apply given TextEdits to content of the TextDocument, and return the resulting content.
export function contentAfterEdits(document: vscode.TextDocument, edits: vscode.TextEdit[]): string {
    let result = document.getText()

    // Precompute offsets (from the original document) and keep original index
    const editsWithOffsets = edits.map((e, i) => ({
        start: document.offsetAt(e.range.start),
        end: document.offsetAt(e.range.end),
        newText: e.newText,
        index: i,
    }))

    // Sort by start offset descendingly.
    // If they are equal (and thus, falsy), sort by end offset descendingly.
    // Reason: If two edits are "replace character 0-0 with xxx" and "replace character 0-1 with nothing",
    // they don't overlap, but the intended resulting edit should NOT remove the first x of xxx, it should
    // remove a character from the original content.
    // Equal ranges (two insertions at one point) keep the order given: apply the later first.
    editsWithOffsets.sort((a, b) => b.start - a.start || b.end - a.end || b.index - a.index)

    for (const edit of editsWithOffsets) {
        result = result.slice(0, edit.start) + edit.newText + result.slice(edit.end)
    }

    return result
}

async function processEditFromDaemon(client: Client, edit: Edit) {
    try {
        await mutex.runExclusive(async () => {
            const state = client.ot_states[edit.uri]
            if (!state) return
            let revision = state.revision
            if (edit.revision !== revision.editor) {
                debug(`Received edit for revision ${edit.revision} (!= ${revision.editor}), ignoring`)
                return
            }

            debug(`Received edit ${edit.revision}`)

            const uri = edit.uri

            // Every daemon message whose revision equals editor_rev ends in exactly one of:
            // applied (daemon += 1), a no-op that counts as applied (daemon += 1), or
            // rejected (an empty delta with revision = daemon is sent and editor += 1).
            // Anything that throws before the edit lands is a rejection, otherwise the
            // daemon would wait for an acknowledgement that never comes.
            const document = documentForUri(uri)
            let worked = false
            let pending: NonNullable<typeof pendingRemote> | null = null
            try {
                if (!document) throw new Error(`No document for URI ${uri}, why is the daemon sending me this?`)
                const textEdits = teamtypevDeltasToVSCodeTextEdits(document, edit.delta)
                const content = contentAfterEdits(document, textEdits)
                if (content === document.getText()) {
                    revision.daemon += 1
                    syncDaemonEdit(state.sync, content)
                    keepBase(uri, state.sync)
                    state.text = content
                    return
                }
                pending = {uri, content, version: document.version, changes: [] as PendingDocumentChange[]}
                pendingRemote = pending
                worked = await applyEdit(document, textEdits)
            } catch (e) {
                vscode.window.showErrorMessage(`Error while processing edit from TeamTypeV daemon: ${e}`)
            } finally {
                if (pending) {
                    if (pendingRemote === pending) pendingRemote = null
                    const remote = pending.changes.findIndex(
                        (c) => c.version === pending!.version + 1 && c.content === pending!.content,
                    )
                    if (worked && remote === -1) {
                        // The remote edit landed but is not a change event of its own (a keystroke
                        // came first, or VS Code merged events). The buffer is the remote edit plus
                        // local changes, so acknowledge it and send the difference as one local edit.
                        revision.daemon += 1
                        syncDaemonEdit(state.sync, pending.content)
                        keepBase(uri, state.sync)
                        const text = document!.getText()
                        rememberRemote(document!, pending.content)
                        rememberLocal(document!, text)
                        const delta = handoffDelta(pending.content, text)
                        if (delta.length) sendEdit(client, state, {uri, revision: revision.daemon, delta}, text)
                        state.text = text
                    } else {
                        pending.changes.forEach((change, i) => {
                            if (worked && i === remote) {
                                revision.daemon += 1
                                syncDaemonEdit(state.sync, change.content)
                                keepBase(uri, state.sync)
                                state.text = change.content
                                rememberRemote(document!, change.content, change.event)
                            } else {
                                rememberLocal(document!, change.content, change.event)
                                processLocalEdit(change.event, change.content)
                            }
                        })
                    }
                }
            }
            // The daemon sends a rejected edit again; one that fails for good would do so for ever.
            state.rejected = worked || pending?.changes.length ? 0 : (state.rejected ?? 0) + 1
            if (state.rejected > MAX_REJECTED) {
                if (document) processUserClose(document)
                delete client.ot_states[uri]
                vscode.window.showErrorMessage(
                    `TeamTypeV stopped sharing ${decodeURI(uri)}: VS Code cannot apply what others changed. ${COPY_FIRST}`,
                )
            } else if (!worked) {
                debug("rejected an applyEdit, sending empty delta")

                const theEdit: Edit = {uri, revision: revision.daemon, delta: []}
                sendEdit(client, state, theEdit, documentForUri(uri)?.getText() ?? state.sync.acked)
            }
        })
    } catch (e) {
        vscode.window.showErrorMessage(`Error while processing edit from TeamTypeV daemon: ${e}`)
    }
}

async function processCursorFromDaemon(cursor: CursorFromDaemon) {
    let uri = cursor.uri

    const document = documentForUri(uri)

    try {
        let selections: vscode.DecorationOptions[] = []
        if (document) {
            selections = cursor.ranges
                .map((r) => teamtypevRangeToVSCodeRange(document, r))
                .map(vsCodeRangeToSelection)
                .map((s) => {
                    return {
                        range: s,
                        hoverMessage: cursor.name,
                    }
                })
        }
        setCursor(cursor.userid, cursor.name || "anonymous", document?.uri ?? vscode.Uri.parse(uri), selections)
    } catch {
        // If we couldn't convert teamtypevRangeToVSCodeRange, it's probably because
        // we received the cursor message before integrating the edits, typing at the end of a line.
        // In practice, this isn't a problem, as the cursor decoration is pushed to the back automatically.
        // TODO: Make the teamtypevRangeToVSCodeRange function still return a proper range?
    }
}

/** Applies the very edits whose result was predicted, or the two could differ at a CRLF line break. */
async function applyEdit(document: vscode.TextDocument, edits: vscode.TextEdit[]): Promise<boolean> {
    debug(`Edit applied to document ${decodeURI(document.uri.toString())}`)
    let workspaceEdit = new vscode.WorkspaceEdit()
    workspaceEdit.set(document.uri, edits)
    return await vscode.workspace.applyEdit(workspaceEdit)
}

/**
 * Sends an edit of the tab, which has the text `text` right after it, and learns from the answer
 * what the daemon has. The returned request does not settle if the client is lost.
 */
function sendEdit(client: Client, state: DocumentOTState, edit: Edit, text: string): Promise<string> {
    let request: Promise<string>
    try {
        const wire = {...edit, delta: edit.delta.map((d) => ({...d, replacement: wellFormed(d.replacement)}))}
        request = client.connection.sendRequest(editType, wire)
    } catch (error) {
        // The connection ended before the process was seen to exit: nothing is sent, the reconnect has it.
        request = Promise.reject(error)
    }
    const count = syncLocalEdit(state.sync, text)
    state.revision.editor += 1
    request.then(
        () => {
            syncAnswered(state.sync, count)
            keepBase(edit.uri, state.sync)
        },
        (error) => (isRefusal(error) ? recover(client, edit.uri, state, error) : connectionFailed(client)),
    )
    return request
}

/**
 * The text as the daemon can hold it: it is Rust text, which has no lone surrogate (a half of a pair
 * a tab can end up with), and JSON with one is refused. Each counts as one character either way, so
 * positions stay the same; the daemon keeps U+FFFD where the tab has the half.
 */
function wellFormed(text: string): string {
    return text.replace(/[\ud800-\udbff](?![\udc00-\udfff])|(?<![\ud800-\udbff])[\udc00-\udfff]/g, "\ufffd")
}

/**
 * Only an error the daemon answers is a refusal; any other failure of a request is the connection.
 * `vscode-jsonrpc` reports a failed write and a disposed connection as `ResponseError`s too, with
 * codes it reserves for itself.
 */
function isRefusal(error: unknown): boolean {
    return error instanceof rpc.ResponseError && !(error.code >= -32099 && error.code <= -32096)
}

/**
 * A request failed without an answer of the daemon (a write to a pipe of a process that ended): the
 * client is as good as lost. Make sure its exit is seen, so that the tabs it holds are reconnected.
 */
function connectionFailed(client: Client) {
    if (!client.lost) client.process.kill()
}

/**
 * The daemon refused an edit (or a save: the file is not shared by this editor), so it has
 * forgotten the file for this client. The tab is opened again on the same client, once, from the
 * text the daemon is known to have, which never includes the refused edit. A refusal while that is
 * still being answered ends the sharing of the tab, with a message, instead of looping.
 */
function recover(client: Client, uri: string, refused: DocumentOTState, error: unknown): Promise<void> {
    return mutex
        .runExclusive(() => {
            const state = client.ot_states[uri]
            const document = documentForUri(uri)
            if (client.lost || deactivating || state !== refused || !document || state.opening === "first") return
            if (state.opening === "again") {
                delete client.ot_states[uri]
                vscode.window.showErrorMessage(
                    `TeamTypeV stopped sharing ${decodeURI(uri)}: the daemon refuses it again (${error}). ${COPY_FIRST}`,
                )
                return
            }
            vscode.window.showWarningMessage(
                `TeamTypeV: the daemon refused an edit to ${decodeURI(uri)} (${error}). Sharing it again; your text is kept.`,
            )
            const {state: again, settled} = attachSession(client, uri, state.sync.acked, document.getText(), "again")
            settled.catch((reason) => {
                if (!isRefusal(reason)) return connectionFailed(client)
                if (client.ot_states[uri] !== again) return
                delete client.ot_states[uri]
                vscode.window.showErrorMessage(
                    `TeamTypeV could not share ${decodeURI(uri)} again: ${reason}. ${COPY_FIRST}`,
                )
            })
        })
        .catch(() => {})
}

function findOrCreateClient(name: string, directory: string): Client {
    // A lost client whose last tab closed holds nothing any more.
    clients = clients.filter((client) => !client.lost || Object.keys(client.ot_states).length > 0)
    // We re-use clients for configs with the same name and directory.
    for (let client of clients) {
        if (client.name === name && client.directory === directory) {
            return client
        }
    }

    // Otherwise, we create a new config and add it to the list of clients.
    let configuration = configurations[name]
    let client = new Client(name, configuration.cmd, directory)
    clients.push(client)
    return client
}

/** A lost client whose last tab closed holds nothing any more. */
function dropClient(client: Client) {
    clearTimeout(client.retryTimer)
    client.retryTimer = undefined
    // The attempt that is running is for tabs that are no more.
    client.probe?.discard()
    clients = clients.filter((other) => other !== client)
}

const RETRY_FIRST_MS = 1000
const RETRY_LAST_MS = 30000
const PROBE_TIMEOUT_MS = 10000

/** The wait before the next attempt to reconnect: short at first, doubling after each failure up to a limit. */
function nextRetryDelayMs(previousMs: number | undefined): number {
    return previousMs === undefined ? RETRY_FIRST_MS : Math.min(previousMs * 2, RETRY_LAST_MS)
}

/** The plugin cannot tell that the daemon runs again, so a lost client with tabs asks now and then. */
function scheduleRetry(client: Client) {
    if (deactivating || client.retryTimer !== undefined) return
    client.retryDelayMs = nextRetryDelayMs(client.retryDelayMs)
    client.retryTimer = setTimeout(() => retry(client), client.retryDelayMs)
}

async function retry(client: Client) {
    clearTimeout(client.retryTimer)
    client.retryTimer = undefined
    const wanted = () => !deactivating && clients.includes(client) && hasTabs(client)
    if (wanted() && !(await reconnect(client).catch(() => false)) && wanted()) scheduleRetry(client)
}

/** Reconnects the tabs of the lost clients of `directory` now, e.g. as the person has started TeamTypeV there. */
async function retryNow(directory: string) {
    const lost = clients.filter((client) => client.lost && client.directory === directory)
    await Promise.all(
        lost.map((client) => {
            client.retryDelayMs = undefined
            return retry(client)
        }),
    )
}

function reconnect(lost: Client): Promise<boolean> {
    lost.reconnecting ??= reconnectTabs(lost).finally(() => (lost.reconnecting = undefined))
    return lost.reconnecting
}

/**
 * Starts a new client for the directory of a lost one. If a daemon answers, every tab of the lost
 * client is opened again on it with the text the daemon last had as base (`attachSession`), the
 * lost client is dropped, and `true` is returned unless the new client is lost in turn. Otherwise
 * nothing changes: no message, the tabs stay with the lost client, and `false` is returned.
 */
async function reconnectTabs(lost: Client): Promise<boolean> {
    const fresh = new Client(lost.name, lost.cmd, lost.directory, true)
    lost.probe = fresh
    const request = Promise.resolve().then(() => fresh.connection.sendRequest("daemonWriter", {}))
    // A daemon that accepts the connection and never answers is as good as none.
    let timer: ReturnType<typeof setTimeout> | undefined
    const timeout = new Promise<boolean>((resolve) => (timer = setTimeout(() => resolve(false), PROBE_TIMEOUT_MS)))
    const up = await Promise.race([unlessLost(fresh, request), timeout]).catch(() => false)
    clearTimeout(timer)
    lost.probe = undefined
    if (!up || deactivating || fresh.lost) {
        fresh.discard()
        return false
    }
    fresh.probing = false
    clients.push(fresh)
    showStatus(true, lost.directory)
    const sessions: Promise<void>[] = []
    // A handler of an edit from the lost client may still run; wait for it, and run to the end
    // without awaiting so that no keystroke falls between reading a tab and tracking it.
    await mutex.runExclusive(() => {
        // The new client may have been lost while waiting; the tabs then stay with the lost one.
        if (fresh.lost) return
        for (const [uri, old] of Object.entries(lost.ot_states)) {
            const document = documentForUri(uri)
            if (!document) {
                delete lost.ot_states[uri]
                continue
            }
            const {state, settled} = attachSession(fresh, uri, old.sync.acked, document.getText())
            delete lost.ot_states[uri]
            sessions.push(
                settled.then(
                    () => {},
                    (error) => {
                        // The new client failing is not the daemon's refusal: it keeps the tab and reconnects it.
                        if (!isRefusal(error)) return connectionFailed(fresh)
                        if (fresh.ot_states[uri] === state) delete fresh.ot_states[uri]
                        vscode.window.showErrorMessage(
                            `TeamTypeV could not reconnect ${decodeURI(uri)}: ${error}. ${COPY_FIRST}`,
                        )
                    },
                ),
            )
        }
    })
    if (!hasTabs(lost)) dropClient(lost)
    await unlessLost(fresh, Promise.all(sessions))
    return !fresh.lost
}

async function activateConfigForTextDocument(name: string, document: vscode.TextDocument, directory: string) {
    const isShared = document.uri.scheme === "teamtypev"
    const key = document.uri.toString()
    if (opening.has(key)) return
    opening.add(key)
    try {
        await (isShared ? joinSharedDocument : openSharedDocument)(name, document, directory)
    } catch (error) {
        vscode.window.showErrorMessage(`TeamTypeV could not transfer this file: ${error}`)
    } finally {
        opening.delete(key)
    }
}

/**
 * Shares a shared tab that no session holds: VS Code restored it after a reload, reopened it, or
 * closed and opened it to change its language. A tab without unsaved text is its own base, so that
 * the daemon answers with what others changed since. A tab with unsaved text may hold what the
 * daemon never got, so its base is what was kept; without that, joining could delete the text.
 */
async function joinSharedDocument(name: string, document: vscode.TextDocument, directory: string) {
    const uri = protocolUri(document)
    const client = findOrCreateClient(name, directory)
    await waitForClosedSession(client, uri)
    if (clientTracksDocument(client, document)) return
    const content = document.getText()
    const base = document.isDirty ? keptBases.get<string>(uri) : content
    if (base === undefined) {
        vscode.window.showErrorMessage(
            `TeamTypeV is not sharing ${decodeURI(uri)}: it cannot tell which of this tab's unsaved text the others have. ${COPY_FIRST}`,
        )
        return
    }
    await startSharedSession(client, uri, base, content, async () => {})
    if (!client.lost) showStatus(true, directory)
}

export async function openSharedDocument(name: string, document: vscode.TextDocument, directory: string) {
    const original = document
    rememberNativeCleanContent(original)
    if (!nativeCleanContents.has(original)) {
        await prepareNativeHandoff(original)
        vscode.window.showErrorMessage(
            "TeamTypeV cannot safely merge this dirty buffer because its original clean text is unknown. Its unsaved edits remain in this read-only tab; reconcile them with the file on disk before sharing.",
        )
        return
    }
    const existing = documentForUri(protocolUri(document))
    if (existing && clientsForDocument(existing).length) {
        await prepareNativeHandoff(original)
        if (original.isDirty) {
            vscode.window.showErrorMessage(
                "TeamTypeV: this file is already shared. Copy the native tab's unsaved edits into the shared tab; the native tab is now read-only.",
            )
            return
        }
        await closeNativeDocument(original)
        await vscode.window.showTextDocument(existing, {preview: false})
        return
    }
    let client = findOrCreateClient(name, directory)
    if (client.lost) {
        // Tabs of the ended connection are still open: reconnect them first, if TeamTypeV runs again.
        await retryNow(directory)
        client = findOrCreateClient(name, directory)
    }
    if (client.lost) {
        vscode.window.showErrorMessage(
            `TeamTypeV stopped while files of '${directory}' were connected, so this file is not shared. Start TeamTypeV again: the open shared tabs there reconnect by themselves, then reopen this file.`,
        )
        return
    }
    try {
        const onDisk = new TextDecoder("utf-8", {fatal: true}).decode(fs.readFileSync(original.uri.fsPath))
        // VS Code ends a line at a lone CR; the daemon, Neovim and Emacs do not. Positions would disagree.
        if (hasLoneCarriageReturn(onDisk) || hasLoneCarriageReturn(original.getText())) {
            throw new Error(
                "the file contains a carriage return (CR) not followed by a line feed, which editors count differently",
            )
        }
        // A daemon that dies after the request was written never answers it: the client is then lost.
        if (!(await unlessLost(client, client.connection.sendRequest("daemonWriter", {})))) {
            throw new Error("TeamTypeV is not running")
        }
        showStatus(true, directory)
        await prepareNativeHandoff(original)
    } catch (error) {
        // A lost client has said itself that TeamTypeV is not running.
        if (!client.lost) {
            vscode.window.showErrorMessage(`TeamTypeV cannot share this file: ${error}`)
        }
        return
    }
    rememberNativeCleanContent(original)
    const initialContent = nativeCleanContents.get(original)!
    const sharedUri = original.uri.with({scheme: "teamtypev"})
    const transferredContent = original.getText()
    const transferredVersion = original.version
    // The shared tab opened here is shared here: it must not also be joined when VS Code reports it.
    opening.add(sharedUri.toString())
    try {
        sharedContents.set(sharedUri.toString(), Buffer.from(initialContent, "utf8"))
        document = await vscode.workspace.openTextDocument(sharedUri)
        sharedContents.delete(sharedUri.toString())
        if (document.getText() !== transferredContent) {
            const transfer = new vscode.WorkspaceEdit()
            transfer.replace(sharedUri, new vscode.Range(0, 0, document.lineCount, 0), transferredContent)
            if (!(await vscode.workspace.applyEdit(transfer))) {
                throw new Error("Could not copy the native edits; the original remains open and read-only")
            }
            // The copy is nothing to take back.
            startHistory(document)
        }
        if (original.version !== transferredVersion) {
            vscode.window.showErrorMessage(
                "TeamTypeV: the native document changed during transfer. Its edits remain in the read-only native tab; sharing has not started.",
            )
            return
        }
        await closeNativeDocument(original)
        const uri = protocolUri(document)
        debug("OPEN " + decodeURI(uri))
        await startSharedSession(client, uri, initialContent, transferredContent, () =>
            vscode.window.showTextDocument(document, {preview: false}),
        )
        debug("Successfully opened. Tracking changes.")
    } finally {
        opening.delete(sharedUri.toString())
    }
}

/** Starts the session, sends `open` (and the handoff edit), and settles when the daemon answered both. */
async function startSharedSession(
    client: Client,
    uri: string,
    initialContent: string,
    transferredContent: string,
    show: () => Thenable<unknown>,
) {
    await waitForClosedSession(client, uri)
    let attached: ReturnType<typeof attachSession> | undefined
    if (!client.lost) {
        try {
            attached = attachSession(client, uri, initialContent, transferredContent)
        } catch {
            // The connection ended before the process was seen to exit.
            connectionFailed(client)
        }
    }
    if (!attached) {
        // The daemon went away since the client was chosen: the tab waits for the reconnect.
        attachWithoutDaemon(client, uri, initialContent, transferredContent)
        await show()
        return
    }
    const {state, settled} = attached
    await show()
    // A lost client never answers: the tab stays attached, and a reconnect takes it over.
    await unlessLost(client, settled).catch((error) => {
        // A failed connection is no refusal: the tab stays for the reconnect.
        if (!isRefusal(error)) return connectionFailed(client)
        // A failed open of an earlier session must not end a session reopened since.
        if (client.ot_states[uri] === state) delete client.ot_states[uri]
        throw error
    })
}

/**
 * Attaches the tab to a client that cannot reach the daemon: the text the daemon has is `base`, and
 * a reconnect sends the rest. The client is kept, or put back, among those with tabs to reconnect.
 */
function attachWithoutDaemon(client: Client, uri: string, base: string, content: string) {
    const sync = syncStart(base)
    client.ot_states[uri] = {revision: new Revision(), text: content, sync}
    keepBase(uri, sync)
    if (!clients.includes(client)) clients.push(client)
    if (client.lost) scheduleRetry(client)
}

/**
 * Attaches the tab to `client` and sends `open` with `base` and then the edit from `base` to the
 * tab's `content`; the daemon merges them with what it has. Nothing here awaits, so no keystroke
 * falls between reading `content` and tracking the tab. Throws if the connection is closed.
 */
function attachSession(
    client: Client,
    uri: string,
    base: string,
    content: string,
    opening: "first" | "again" = "first",
) {
    const state: DocumentOTState = {
        revision: new Revision(),
        text: content,
        sync: syncStart(base),
        opening,
    }
    const opened = client.connection.sendRequest("open", {uri, content: wellFormed(base), daemonWrites: true})
    const edited = editsBetween(base, content).map(({delta, text}) =>
        sendEdit(client, state, {uri, revision: 0, delta}, text),
    )
    // Set last: a send on a closed connection throws, and no tab is then left attached to it.
    client.ot_states[uri] = state
    keepBase(uri, state.sync)
    const settled = Promise.all([opened, ...edited])
    settled.then(
        () => (state.opening = undefined),
        () => {},
    )
    return {state, settled}
}

/** The most inserted and deleted characters, and the most comparisons, that `editsBetween` goes through. */
const MAX_DIFF_COST = 3000
const MAX_DIFF_WORK = 20_000_000
const MAX_EDITS = 32

/**
 * The changed stretches between two texts of characters, by the shortest edit script of Myers (the
 * work is that of the size of the texts plus the square of the changes, not of their product), or
 * undefined when the texts differ by more than `MAX_DIFF_COST` characters or the work goes beyond
 * `MAX_DIFF_WORK` comparisons. Positions are indexes of `a` and `b`.
 */
function changedStretches(
    a: string[],
    b: string[],
): {aFrom: number; aTo: number; bFrom: number; bTo: number}[] | undefined {
    const [n, m] = [a.length, b.length]
    const limit = Math.min(n + m, MAX_DIFF_COST)
    const reach = new Int32Array(2 * limit + 3) // furthest x on each diagonal k = x - y, at k + limit + 1
    const trace: Int32Array[] = []
    let work = 0
    let cost = -1
    for (let d = 0; d <= limit && cost < 0; d++) {
        trace.push(reach.slice(limit + 1 - d, limit + 2 + d)) // the diagonals -d to d before this round
        for (let k = -d; k <= d; k += 2) {
            const at = k + limit + 1
            let x = k === -d || (k !== d && reach[at - 1] < reach[at + 1]) ? reach[at + 1] : reach[at - 1] + 1
            let y = x - k
            for (; x < n && y < m && a[x] === b[y]; x++, y++) work++
            work += 1
            reach[at] = x
            if (x >= n && y >= m) {
                cost = d
                break
            }
        }
        if (work > MAX_DIFF_WORK) return undefined
    }
    if (cost < 0) return undefined
    // Back from the end: each round was a deletion (right) or an insertion (down) after a diagonal.
    const deleted = new Uint8Array(n)
    const inserted = new Uint8Array(m)
    let [x, y] = [n, m]
    for (let d = cost; d > 0; d--) {
        const before = trace[d] // diagonal k at k + d
        const k = x - y
        const down = k === -d || (k !== d && before[k - 1 + d] < before[k + 1 + d])
        const prevX = before[(down ? k + 1 : k - 1) + d]
        const prevY = prevX - (down ? k + 1 : k - 1)
        const [stepX, stepY] = down ? [prevX, prevY + 1] : [prevX + 1, prevY]
        while (x > stepX && y > stepY) {
            x--
            y--
        }
        if (down) inserted[prevY] = 1
        else deleted[prevX] = 1
        ;[x, y] = [prevX, prevY]
    }
    const stretches: {aFrom: number; aTo: number; bFrom: number; bTo: number}[] = []
    for (let i = 0, j = 0; i < n || j < m;) {
        if (!(i < n && deleted[i]) && !(j < m && inserted[j])) {
            i++
            j++
            continue
        }
        const stretch = {aFrom: i, aTo: i, bFrom: j, bTo: j}
        while (i < n && deleted[i]) i++
        while (j < m && inserted[j]) j++
        stretch.aTo = i
        stretch.bTo = j
        stretches.push(stretch)
    }
    return stretches
}

/**
 * The edits that turn `before` into `after`, in the order to send them at one revision: one per
 * changed stretch, last stretch first so that each one's positions are those of `before`, each with
 * the text it leaves. One edit for the whole span between the first and the last change would
 * delete and insert again the text between them, which undoes what another side changed there or
 * repeats it. Falls back to that single edit when the texts differ by too much for `changedStretches`
 * or in more than `MAX_EDITS` stretches; the text is then right, but the unchanged text between the
 * first and the last change is replaced as well.
 */
function editsBetween(before: string, after: string): {delta: Delta[]; text: string}[] {
    const a = Array.from(before)
    const b = Array.from(after)
    let start = 0
    while (start < a.length && start < b.length && a[start] === b[start]) start++
    let endA = a.length
    let endB = b.length
    while (endA > start && endB > start && a[endA - 1] === b[endB - 1]) {
        endA--
        endB--
    }
    if (start === endA && start === endB) return []
    const whole = () => [{delta: handoffDelta(before, after), text: after}]
    const found = changedStretches(a.slice(start, endA), b.slice(start, endB))
    if (!found || found.length > MAX_EDITS) return whole()
    const stretches = keepLineBreaksWhole(
        a,
        b,
        found.map((s) => ({aFrom: start + s.aFrom, aTo: start + s.aTo, bFrom: start + s.bFrom, bTo: start + s.bTo})),
    )
    const lineStarts = [0]
    a.forEach((char, offset) => char === "\n" && lineStarts.push(offset + 1))
    const position = (offset: number): Position => {
        let line = lineStarts.length - 1
        while (lineStarts[line] > offset) line--
        return {line, character: offset - lineStarts[line]}
    }
    const edits = []
    let tail = a.slice(stretches[stretches.length - 1].aTo).join("")
    for (let k = stretches.length - 1; k >= 0; k--) {
        const {aFrom, aTo, bFrom, bTo} = stretches[k]
        const replacement = b.slice(bFrom, bTo).join("")
        tail = replacement + tail
        const delta = [{range: {start: position(aFrom), end: position(aTo)}, replacement}]
        edits.push({delta, text: a.slice(0, aFrom).join("") + tail})
        if (k > 0) tail = a.slice(stretches[k - 1].aTo, aFrom).join("") + tail
    }
    return edits
}

/**
 * The edits for the changes of one VS Code event, which turned `before` into `after`. The daemon
 * takes a single operation per edit, so each change is one edit. The positions of all changes are
 * those of `before` and VS Code does not promise an order, so they are applied from the last
 * position to the first, where each leaves the positions of the next valid, each edit with the text
 * it leaves. Changes at one position are tried in both orders. When the changes overlap, are too
 * many, split or make a surrogate pair, or do not give `after`, the edits come from the difference
 * of the texts instead.
 */
function editsOfChanges(
    before: string,
    changes: readonly {range: vscode.Range; text: string}[],
    after: string,
): {delta: Delta[]; text: string}[] {
    const lineStarts = [0]
    for (let i = 0; i < before.length; i++) if (before[i] === "\n") lineStarts.push(i + 1)
    const offset = (p: vscode.Position) => (p.line < lineStarts.length ? lineStarts[p.line] + p.character : NaN)
    const position = (at: number): Position => {
        let line = lineStarts.length - 1
        while (lineStarts[line] > at) line--
        return {line, character: Array.from(before.slice(lineStarts[line], at)).length}
    }
    const parsed = changes
        .map((change, index) => ({
            start: offset(change.range.start),
            end: offset(change.range.end),
            text: change.text,
            index,
        }))
        .filter((change) => change.start !== change.end || change.text !== "")
    const valid = parsed.every((change) => change.start <= change.end && change.end <= before.length)
    if (valid && parsed.length <= MAX_EDITS) {
        for (const sign of [1, -1]) {
            const order = [...parsed].sort((a, b) => b.start - a.start || b.end - a.end || sign * (b.index - a.index))
            if (order.some((change, i) => i > 0 && change.end > order[i - 1].start)) break
            let text = before
            let counted = true
            const edits = order.map((change) => {
                // The daemon counts characters (code points): a change in the middle of a surrogate pair,
                // or one that makes a pair of its neighbours, would not count the same there.
                const [left, removed, right] = [
                    text.slice(Math.max(0, change.start - 1), change.start),
                    text.slice(change.start, change.end),
                    text.slice(change.end, change.end + 1),
                ]
                const splits = (at: number) =>
                    at > 0 &&
                    at < text.length &&
                    isHighSurrogate(text.charCodeAt(at - 1)) &&
                    isLowSurrogate(text.charCodeAt(at))
                if (splits(change.start) || splits(change.end)) counted = false
                const length = (chars: string) => Array.from(chars).length
                const grows = length(change.text) - length(removed)
                if (length(left + change.text + right) - length(left + removed + right) !== grows) counted = false
                text = text.slice(0, change.start) + change.text + text.slice(change.end)
                const range = {start: position(change.start), end: position(change.end)}
                return {delta: [{range, replacement: change.text}], text}
            })
            if (counted && text === after) return edits
        }
    }
    return editsBetween(before, after)
}

/** Waits for `promise`, or for the client to be lost, which it reports as `false`. */
function unlessLost(client: Client, promise: Promise<unknown>): Promise<boolean> {
    return new Promise((resolve, reject) => {
        const onLost = () => resolve(false)
        if (client.lost) onLost()
        else client.lostCallbacks.add(onLost)
        promise.then(
            () => {
                client.lostCallbacks.delete(onLost)
                resolve(true)
            },
            (error) => {
                client.lostCallbacks.delete(onLost)
                reject(error)
            },
        )
    })
}

function hasLoneCarriageReturn(text: string): boolean {
    return /\r(?!\n)/.test(text)
}

/** `at` lies between the CR and the LF of a line break. VS Code has no position there; the daemon has. */
function insideLineBreak(chars: string[], at: number): boolean {
    return at > 0 && at < chars.length && chars[at - 1] === "\r" && chars[at] === "\n"
}

/**
 * Widens the stretches that start or end between the CR and the LF of a line break (a diff may
 * place a change there when both texts have such breaks next to each other) by that line break's
 * characters, which are the same on both sides, and merges those that then touch.
 */
function keepLineBreaksWhole(
    a: string[],
    b: string[],
    stretches: {aFrom: number; aTo: number; bFrom: number; bTo: number}[],
) {
    const out: typeof stretches = []
    for (const stretch of stretches) {
        const s = {...stretch}
        while (insideLineBreak(a, s.aFrom) || insideLineBreak(b, s.bFrom)) {
            s.aFrom--
            s.bFrom--
        }
        while (insideLineBreak(a, s.aTo) || insideLineBreak(b, s.bTo)) {
            s.aTo++
            s.bTo++
        }
        const last = out[out.length - 1]
        if (last && s.aFrom <= last.aTo) {
            last.aTo = Math.max(last.aTo, s.aTo)
            last.bTo = Math.max(last.bTo, s.bTo)
        } else out.push(s)
    }
    return out
}

/** Preserves local edits as one operation against the native document's original version. */
function handoffDelta(before: string, after: string): Delta[] {
    const oldChars = Array.from(before)
    const newChars = Array.from(after)
    let start = 0
    while (start < oldChars.length && start < newChars.length && oldChars[start] === newChars[start]) start++
    let end = oldChars.length
    let newEnd = newChars.length
    while (end > start && newEnd > start && oldChars[end - 1] === newChars[newEnd - 1]) {
        end--
        newEnd--
    }
    if (start === end && start === newEnd) return []
    // Not between the CR and the LF of a line break, where VS Code has no position.
    while (insideLineBreak(oldChars, start) || insideLineBreak(newChars, start)) start--
    while (insideLineBreak(oldChars, end) || insideLineBreak(newChars, newEnd)) {
        end++
        newEnd++
    }
    const position = (offset: number): Position => {
        const lines = oldChars.slice(0, offset).join("").split("\n")
        return {line: lines.length - 1, character: Array.from(lines[lines.length - 1]).length}
    }
    return [{range: {start: position(start), end: position(end)}, replacement: newChars.slice(start, newEnd).join("")}]
}

async function prepareNativeHandoff(original: vscode.TextDocument) {
    await vscode.window.showTextDocument(original, {preview: false})
    if (vscode.window.activeTextEditor?.document !== original) {
        throw new Error("The active editor changed before the native document could be made read-only")
    }
    await vscode.commands.executeCommand("workbench.action.files.setActiveEditorReadonlyInSession")
    if (vscode.window.activeTextEditor?.document !== original) {
        throw new Error("The active editor changed while preparing the native document")
    }
}

async function closeNativeDocument(original: vscode.TextDocument) {
    await vscode.window.showTextDocument(original, {preview: false})
    await vscode.commands.executeCommand("workbench.action.revertAndCloseActiveEditor")
    const tabs = vscode.window.tabGroups.all
        .flatMap((group) => group.tabs)
        .filter(
            (tab) => tab.input instanceof vscode.TabInputText && tab.input.uri.toString() === original.uri.toString(),
        )
    if (tabs.length && !(await vscode.window.tabGroups.close(tabs))) {
        throw new Error("TeamTypeV could not close the read-only native tabs; sharing has not started")
    }
}

async function processUserOpen(document: vscode.TextDocument) {
    rememberNativeCleanContent(document)
    // Ignore documents using the git: scheme, which is used by VS Code's Git integration.
    if (document.uri.scheme !== "file" && document.uri.scheme !== "teamtypev") {
        return
    }

    for (let name of Object.keys(configurations)) {
        let configuration = configurations[name]
        const filename = document.fileName
        for (let rootMarker of configuration.rootMarkers) {
            const directory = findMarkerDirectory(path.dirname(filename), rootMarker)
            if (directory) {
                activateConfigForTextDocument(name, document, directory)
            }
        }
    }
}

function clientsForDocument(document: vscode.TextDocument): Client[] {
    return clients.filter((client) => clientTracksDocument(client, document))
}

function clientTracksDocument(client: Client, document: vscode.TextDocument): boolean {
    return document.uri.scheme === "teamtypev" && Object.keys(client.ot_states).includes(protocolUri(document))
}

/** Daemon messages of a closed session are told apart from a reopened one only by their position in the stream. */
const closingDocuments = new Map<string, Promise<unknown>>()

function closingKey(client: Client, uri: string): string {
    return `${client.name}\0${client.directory}\0${uri}`
}

function processUserClose(document: vscode.TextDocument) {
    for (let client of clientsForDocument(document)) {
        const uri = protocolUri(document)
        // A lost client has no daemon to tell, and no answer to wait for.
        if (!client.lost) {
            try {
                const closing = unlessLost(client, client.connection.sendRequest(closeType, {uri})).catch(() => {})
                closingDocuments.set(closingKey(client, uri), closing)
            } catch {
                // The connection ended before the process was seen to exit: nothing to tell.
                connectionFailed(client)
            }
        }

        delete client.ot_states[uri]
        // A tab without unsaved text is its own base when joined again.
        if (!document.isDirty) keptBases.update(uri, undefined)
        if (client.lost && !hasTabs(client)) dropClient(client)
    }
}

/**
 * Wait until every daemon message of the previous session for `uri` has been handled. The daemon
 * answers `close` after the edits it sent before it, and messages are read in order, so once the
 * answer arrived (and the handlers queued on the mutex ran) a reopened session starts clean:
 * an old message with revision == the new editor revision would otherwise be applied.
 */
async function waitForClosedSession(client: Client, uri: string) {
    const key = closingKey(client, uri)
    const closing = closingDocuments.get(key)
    if (closing) {
        await closing
        if (closingDocuments.get(key) === closing) closingDocuments.delete(key)
    }
    await mutex.runExclusive(() => {})
}

// NOTE: We might get multiple events per document.version,
// as the _state_ of the document might change (like isDirty).
function processUserEdit(event: vscode.TextDocumentChangeEvent) {
    rememberNativeChange(event)
    if (event.contentChanges.length === 0) return
    const uri = protocolUri(event.document)
    if (pendingRemote?.uri === uri) {
        pendingRemote.changes.push({event, content: event.document.getText(), version: event.document.version})
        return
    }
    const content = event.document.getText()
    if (pendingStep?.document === event.document && !pendingStep.done && pendingStep.content === content) {
        histories.get(event.document)?.done(pendingStep.kind)
        pendingStep.done = true
    } else rememberLocal(event.document, content, event)
    processLocalEdit(event, content)
}

function changesOfEvent(event?: vscode.TextDocumentChangeEvent): Change[] {
    return (event?.contentChanges ?? []).map((change) => ({
        start: change.rangeOffset,
        end: change.rangeOffset + change.rangeLength,
        text: change.text,
    }))
}

function rememberLocal(document: vscode.TextDocument, content: string, event?: vscode.TextDocumentChangeEvent) {
    histories.get(document)?.local(changesOfEvent(event), content)
}

function rememberRemote(document: vscode.TextDocument, content: string, event?: vscode.TextDocumentChangeEvent) {
    // Without an event, `content` is what was asked for: VS Code gives its line breaks the file's kind.
    const crlf = !event && document.eol === vscode.EndOfLine.CRLF
    histories.get(document)?.remote(changesOfEvent(event), crlf ? content.replace(/\r?\n/g, "\r\n") : content)
}

function startHistory(document: vscode.TextDocument) {
    if (document.uri.scheme === "teamtypev") histories.set(document, new History(document.getText()))
}

/**
 * Takes back, or makes again, the last change of the user in the shared tab in front. Bound to the
 * keys of VS Code's own undo, whose history has the edits of the others too.
 */
async function stepHistory(kind: "undo" | "redo") {
    const editor = vscode.window.activeTextEditor
    const history = editor && histories.get(editor.document)
    if (!history) return
    const document = editor.document
    // No edit of others is applied meanwhile. A key typed meanwhile makes VS Code refuse the edit.
    await mutex.runExclusive(async () => {
        for (let refused = 0; refused < 3;) {
            const next = history.next(kind)
            if (!next) return
            const version = document.version
            let edits = next.changes.map((change) =>
                vscode.TextEdit.replace(
                    new vscode.Range(document.positionAt(change.start), document.positionAt(change.end)),
                    change.text,
                ),
            )
            if (contentAfterEdits(document, edits) !== next.text) {
                // A change in the middle of a CRLF, which has no position in VS Code.
                edits = [lineBreakSafeEdit(document, handoffDelta(document.getText(), next.text))]
            }
            const step = (pendingStep = {document, kind, content: next.text, done: false})
            const worked = await applyEdit(document, edits)
            pendingStep = null
            if (!step.done) {
                if (!worked) {
                    refused++
                    continue
                }
                // VS Code made something else of it, or nothing, as with line breaks: it never works.
                history.drop(kind)
                if (document.version === version) continue
                return
            }
            // A cursor at the end of each change.
            let moved = 0
            editor.selections = next.changes.map(({start, end, text}) => {
                const at = document.positionAt(start + text.length + moved)
                moved += text.length - (end - start)
                return new vscode.Selection(at, at)
            })
            editor.revealRange(editor.selection)
            return
        }
    })
}

/** `content` is the text of the document right after the change. */
function processLocalEdit(event: vscode.TextDocumentChangeEvent, content: string) {
    for (let client of clientsForDocument(event.document)) {
        // The edit stays in the tab; the reconnect to a running daemon sends it with the rest.
        if (client.lost) continue
        try {
            let document = event.document

            const uri = protocolUri(document)

            const state = client.ot_states[uri]
            const revision = state.revision

            // interestingly this seems to block when it can't send
            for (const {delta, text} of editsOfChanges(state.text, event.contentChanges, content)) {
                sendEdit(client, state, {uri, revision: revision.daemon, delta}, text).catch(() => {
                    // A refusal is answered by `recover`, and a lost client by the reconnect.
                })
                debug(`sent edit for dR ${revision.daemon} (having edR ${revision.editor})`)
            }
            state.text = content
        } catch (e) {
            vscode.window.showErrorMessage(`Error while sending edit to TeamTypeV daemon: ${e}`)
        }
    }
}

export function processSelection(event: vscode.TextEditorSelectionChangeEvent) {
    for (let client of clientsForDocument(event.textEditor.document)) {
        if (client.lost) continue
        // 🧑 "handle the error the way the plugin handled such positions before, without crashing"
        try {
            let uri = protocolUri(event.textEditor.document)
            // The document itself: a remote edit moves the cursor before the state has its text.
            let content = getLines(event.textEditor.document)
            let ranges = event.selections.map((s) => {
                return vsCodeRangeToTeamtypevRange(content, s)
            })
            client.connection.sendNotification(cursorType, {uri, ranges})
        } catch (e) {
            vscode.window.showErrorMessage(`Error while sending cursor to TeamTypeV daemon: ${e}`)
        }
    }
}

function showCursorNotification() {
    vscode.window.showInformationMessage(getCursorInfo(), {modal: true})
}

export function activate(context: vscode.ExtensionContext) {
    debug("TeamTypeV extension activated!")

    // 🧑 "Treat us as a separate project."
    configurations = vscode.workspace.getConfiguration("teamtypev").get<{[key: string]: Configuration}>("configs", {})
    keptBases = context.workspaceState

    context.subscriptions.push(
        vscode.workspace.registerFileSystemProvider("teamtypev", new SharedFileSystem(), {isCaseSensitive: true}),
        vscode.workspace.onDidChangeTextDocument(processUserEdit),
        vscode.workspace.onDidOpenTextDocument((document) => {
            startHistory(document)
            return processUserOpen(document)
        }),
        vscode.workspace.onDidCloseTextDocument(processUserClose),
        vscode.window.onDidChangeTextEditorSelection(processSelection),
        vscode.window.onDidChangeActiveTextEditor(drawCursors),
        vscode.commands.registerCommand("teamtypev.showCursors", showCursorNotification),
        vscode.commands.registerCommand("teamtypev.undo", () => stepHistory("undo")),
        vscode.commands.registerCommand("teamtypev.redo", () => stepHistory("redo")),
        vscode.commands.registerCommand("teamtypev.share", share),
        vscode.commands.registerCommand("teamtypev.join", join),
        vscode.commands.registerCommand("teamtypev.restart", (directory: string) => {
            restart(directory)
            retryNow(directory)
        }),
    )

    vscode.workspace.textDocuments.forEach(startHistory)
    openCurrentTextDocuments()

    debug("End of activation")
}

export function deactivate() {
    deactivating = true
    disposeStatus()
    clients.forEach((client) => {
        clearTimeout(client.retryTimer)
        client.probe?.discard()
        client.connection.dispose()
        client.process.kill()
    })
    clients = []
}

function debug(text: string) {
    // Disabled because we don't need it right now.
    // console.log(Date.now() - t0 + " " + text)
}

function die(text: string): never {
    vscode.window.showErrorMessage(text)
    throw new Error(text)
}

function getLines(document: vscode.TextDocument): string[] {
    let lines = new Array(document.lineCount)
    for (let line = 0; line < document.lineCount; line++) {
        lines[line] = document.lineAt(line).text
    }
    return lines
}
