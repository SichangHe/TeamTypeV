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
    content: string[]
}

class Client {
    name: string
    ot_states: {[uri: string]: DocumentOTState} = {}
    diskSync = new Set<string>()
    process: cp.ChildProcess
    connection: rpc.MessageConnection
    directory: string

    constructor(name: string, cmd: string[], directory: string) {
        this.name = name
        this.directory = directory

        this.process = cp.spawn(cmd[0], cmd.slice(1), {cwd: directory})

        this.process.on("error", (err) => {
            vscode.window.showErrorMessage(
                `Failed to start Teamtype client. Maybe the command is not in your PATH?: ${err.message}`,
            )
        })

        this.process.on("exit", () => {
            vscode.window.showErrorMessage(
                `Connection to Teamtype daemon in '${directory}' lost or failed to initiate. Maybe there's no daemon running there?`,
            )
        })

        if (!this.process.stdout || !this.process.stdin) {
            die("Failed to spawn Teamtype client (no stdin/stdout)")
        }

        this.connection = rpc.createMessageConnection(
            new rpc.StreamMessageReader(this.process.stdout),
            new rpc.StreamMessageWriter(this.process.stdin),
        )

        this.connection.onNotification("edit", (edit) => processEditFromDaemon(this, edit))
        this.connection.onNotification("cursor", processCursorFromDaemon)

        // Start the connection
        this.connection.listen()
    }
}

let configurations: {[key: string]: Configuration} = {}
let clients: Client[] = []
const knownDiskContents = new Map<string, string>()
const reloadingFiles = new Set<string>()
const pendingSaves = new Set<string>()

// TODO: if we load from disk, this will also cause edits :-/
let t0 = Date.now()
const mutex = new Mutex()
let expectedContentAfterRemoteEdit: string | null = null

const openType = new rpc.RequestType<
    {uri: string; content: string; savesFile: boolean; diskSync: boolean},
    string,
    void
>("open")
const closeType = new rpc.RequestType<{uri: string}, string, void>("close")
const savingType = new rpc.RequestType<{uri: string}, string, void>("saving")
const savedType = new rpc.RequestType<{uri: string; content: string}, string, void>("saved")
const reloadType = new rpc.RequestType<Edit, string, void>("reload")
const editType = new rpc.RequestType<Edit, string, void>("edit")
const cursorType = new rpc.NotificationType<Cursor>("cursor")

function uriToFname(uri: string): string {
    const prefix = "file://"
    if (!uri.startsWith(prefix)) {
        console.error(`expected URI prefix for '${uri}'`)
    }
    return uri.slice(prefix.length)
}

// helpful: https://stackoverflow.com/a/54369605
function UTF16CodeUnitOffsetToCharOffset(utf16CodeUnitOffset: number, content: string): number {
    if (utf16CodeUnitOffset > content.length) {
        throw new Error(
            `Could not convert UTF-16 code unit offset ${utf16CodeUnitOffset} to char offset in string '${content}'`,
        )
    }
    return [...content.slice(0, utf16CodeUnitOffset)].length
}

function charOffsetToUTF16CodeUnitOffset(charOffset: number, content: string): number {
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

function vsCodeRangeToTeamtypeRange(content: string[], range: vscode.Range): Range {
    return {
        start: vsCodePositionToTeamtypePosition(content, range.start),
        end: vsCodePositionToTeamtypePosition(content, range.end),
    }
}

function vsCodePositionToTeamtypePosition(content: string[], position: vscode.Position): Position {
    let lineText = content[position.line]
    return {
        line: position.line,
        character: UTF16CodeUnitOffsetToCharOffset(position.character, lineText),
    }
}

function teamtypePositionToVSCodePosition(document: vscode.TextDocument, position: Position): vscode.Position {
    let lineText = document.lineAt(position.line).text
    return new vscode.Position(position.line, charOffsetToUTF16CodeUnitOffset(position.character, lineText))
}

function teamtypeRangeToVSCodeRange(document: vscode.TextDocument, range: Range): vscode.Range {
    return new vscode.Range(
        teamtypePositionToVSCodePosition(document, range.start),
        teamtypePositionToVSCodePosition(document, range.end),
    )
}

function teamtypeDeltasToVSCodeTextEdits(document: vscode.TextDocument, deltas: Delta[]): vscode.TextEdit[] {
    return deltas.map((delta) => {
        let range = teamtypeRangeToVSCodeRange(document, delta.range)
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
    return vscode.workspace.textDocuments.find((doc) => doc.uri.toString() === uri)
}

// Apply given TextEdits to content of the TextDocument, and return the resulting content.
export function contentAfterEdits(document: vscode.TextDocument, edits: vscode.TextEdit[]): string {
    let result = document.getText()

    // Precompute offsets (from the original document) and keep original index
    const editsWithOffsets = edits.map((e, i) => ({
        start: document.offsetAt(e.range.start),
        end: document.offsetAt(e.range.end),
        newText: e.newText,
    }))

    // Sort by start offset descendingly.
    // If they are equal (and thus, falsy), sort by end offset descendingly.
    // Reason: If two edits are "replace character 0-0 with xxx" and "replace character 0-1 with nothing",
    // they don't overlap, but the intended resulting edit should NOT remove the first x of xxx, it should
    // remove a character from the original content.
    editsWithOffsets.sort((a, b) => b.start - a.start || b.end - a.end)

    for (const edit of editsWithOffsets) {
        result = result.slice(0, edit.start) + edit.newText + result.slice(edit.end)
    }

    return result
}

async function processEditFromDaemon(client: Client, edit: Edit) {
    try {
        await mutex.runExclusive(async () => {
            let revision = client.ot_states[edit.uri].revision
            if (edit.revision !== revision.editor) {
                debug(`Received edit for revision ${edit.revision} (!= ${revision.editor}), ignoring`)
                return
            }

            debug(`Received edit ${edit.revision}`)

            if (edit.delta.length === 0) {
                revision.daemon += 1
                return
            }

            const uri = edit.uri

            const document = documentForUri(uri)
            if (document) {
                let textEdits = teamtypeDeltasToVSCodeTextEdits(document, edit.delta)
                expectedContentAfterRemoteEdit = contentAfterEdits(document, textEdits)
                let worked = await applyEdit(client, document, edit)
                if (worked) {
                    revision.daemon += 1
                    // Attempt auto-save to avoid the situation where one user closes a modified
                    // document without saving, which will cause VS Code to undo the dirty changes.
                    saveDocument(document)
                } else {
                    debug("rejected an applyEdit, sending empty delta")

                    if (expectedContentAfterRemoteEdit === null) {
                        // The user made an edit that resulted in the same content, we (wrongly) ignored it, and didn't
                        // send it to the daemon.
                        // We're going to accept this edge-case, but should increase the daemon revision, to simulate
                        // a successful application of the remote edit.
                        // TODO: We could even try to send out the edit again now!
                        debug("the case")
                        revision.daemon += 1
                    } else {
                        debug("the other case")
                        // Otherwise, send back an empty delta (TODO I don't remember why?)
                        let theEdit: Edit = {uri, revision: revision.daemon, delta: []}
                        client.connection.sendRequest(editType, theEdit)
                        revision.editor += 1
                        expectedContentAfterRemoteEdit = null
                    }
                }
            } else {
                throw new Error(`No document for URI ${uri}, why is the daemon sending me this?`)
            }
        })
    } catch (e) {
        vscode.window.showErrorMessage(`Error while processing edit from Teamtype daemon: ${e}`)
    }
}

async function processCursorFromDaemon(cursor: CursorFromDaemon) {
    let uri = cursor.uri

    const document = documentForUri(uri)

    try {
        let selections: vscode.DecorationOptions[] = []
        if (document) {
            selections = cursor.ranges
                .map((r) => teamtypeRangeToVSCodeRange(document, r))
                .map(vsCodeRangeToSelection)
                .map((s) => {
                    return {
                        range: s,
                        hoverMessage: cursor.name,
                    }
                })
        }
        setCursor(cursor.userid, cursor.name || "anonymous", vscode.Uri.parse(uri), selections)
    } catch {
        // If we couldn't convert teamtypeRangeToVSCodeRange, it's probably because
        // we received the cursor message before integrating the edits, typing at the end of a line.
        // In practice, this isn't a problem, as the cursor decoration is pushed to the back automatically.
        // TODO: Make the teamtypeRangeToVSCodeRange function still return a proper range?
    }
}

async function applyEdit(client: Client, document: vscode.TextDocument, edit: Edit): Promise<boolean> {
    let edits = []
    for (const delta of edit.delta) {
        const range = teamtypeRangeToVSCodeRange(document, delta.range)
        let edit = new vscode.TextEdit(range, delta.replacement)
        debug(`Edit applied to document ${decodeURI(document.uri.toString())}`)
        edits.push(edit)
    }
    let workspaceEdit = new vscode.WorkspaceEdit()
    workspaceEdit.set(document.uri, edits)
    let worked = await vscode.workspace.applyEdit(workspaceEdit)

    // TODO: Make this more efficient by replacing only the changed lines.
    // The challenge with that is that we need to compute how many lines are
    // left after the edit.
    if (worked) {
        updateContents(client, document)
    }
    return worked
}

function findOrCreateClient(name: string, directory: string): Client {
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

function activateConfigForTextDocument(name: string, document: vscode.TextDocument, directory: string) {
    let client = findOrCreateClient(name, directory)

    const uri = document.uri.toString()
    debug("OPEN " + decodeURI(uri))
    const content = document.getText()
    const disk = readDisk(document)
    if (disk !== undefined) knownDiskContents.set(uri, disk)
    client.connection
        // This plugin saves the document after each change, so the daemon leaves the file to it.
        .sendRequest(openType, {uri, content, savesFile: true, diskSync: true})
        .then((result) => {
            if (result === "success:diskSync") client.diskSync.add(uri)
            client.ot_states[uri] = {
                revision: new Revision(),
                content: getLines(document),
            }

            updateContents(client, document)
            debug("Successfully opened. Tracking changes.")
        })
        .catch(() => {
            debug("OPEN failed")
        })
}

async function processUserOpen(document: vscode.TextDocument) {
    // Ignore documents using the git: scheme, which is used by VS Code's Git integration.
    if (document.uri.scheme !== "file") {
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
    return Object.keys(client.ot_states).includes(document.uri.toString())
}

function processUserClose(document: vscode.TextDocument) {
    for (let client of clientsForDocument(document)) {
        const uri = document.uri.toString()
        client.connection.sendRequest(closeType, {uri})

        delete client.ot_states[uri]
    }
    knownDiskContents.delete(document.uri.toString())
    reloadingFiles.delete(document.uri.toString())
    pendingSaves.delete(document.uri.toString())
}

function isRemoteEdit(event: vscode.TextDocumentChangeEvent): boolean {
    let actualContent = event.document.getText()
    return actualContent === expectedContentAfterRemoteEdit
}

function isDiskReload(event: vscode.TextDocumentChangeEvent): boolean {
    if (
        event.contentChanges.length === 0 ||
        event.document.isDirty ||
        pendingSaves.has(event.document.uri.toString()) ||
        event.reason !== undefined ||
        event.document.uri.scheme !== "file"
    )
        return false
    const disk = readDisk(event.document)
    return disk === event.document.getText() && disk !== knownDiskContents.get(event.document.uri.toString())
}

function readDisk(document: vscode.TextDocument): string | undefined {
    try {
        const text = new TextDecoder("utf-8", {fatal: true}).decode(fs.readFileSync(document.uri.fsPath))
        return text.includes("\0") ? undefined : text
    } catch {
        return undefined
    }
}

/** Refreshes VS Code's file timestamp through a reload; the daemon restores shared typing. */
export function saveDocument(document: vscode.TextDocument) {
    const uri = document.uri.toString()
    if (
        document.isClosed ||
        reloadingFiles.has(uri) ||
        pendingSaves.has(uri) ||
        clientsForDocument(document).length === 0
    )
        return
    const disk = readDisk(document)
    if (disk === undefined) return
    const previous = knownDiskContents.get(uri)
    if (disk !== undefined && previous !== undefined && disk !== previous) {
        debug(`Disk differs before save: disk=${disk.length} baseline=${previous.length}`)
        if (vscode.window.activeTextEditor?.document !== document) return
        if (!clientsForDocument(document).every((client) => client.diskSync.has(uri))) return
        reloadingFiles.add(uri)
        const editor = vscode.window.activeTextEditor
        const selections = editor?.selections
        const visibleRanges = editor?.visibleRanges
        knownDiskContents.set(uri, disk)
        void vscode.commands.executeCommand("workbench.action.files.revert").then(
            () => {
                if (editor && selections) editor.selections = selections
                if (editor && visibleRanges?.length) editor.revealRange(visibleRanges[0])
                reloadingFiles.delete(uri)
                saveDocument(document)
            },
            () => reloadingFiles.delete(uri),
        )
        return
    }
    pendingSaves.add(uri)
    void document.save().then(
        (saved) => {
            pendingSaves.delete(uri)
            if ((saved && document.isDirty) || (!saved && readDisk(document) !== disk)) saveDocument(document)
        },
        () => pendingSaves.delete(uri),
    )
}

// NOTE: We might get multiple events per document.version,
// as the _state_ of the document might change (like isDirty).
function processUserEdit(event: vscode.TextDocumentChangeEvent) {
    const documentClients = clientsForDocument(event.document)
    if (documentClients.length === 0) return
    if (isRemoteEdit(event)) {
        expectedContentAfterRemoteEdit = null
        debug("Ignoring remote event (we have caused it)")
        return
    }
    const uri = event.document.uri.toString()
    const diskReload =
        isDiskReload(event) || (reloadingFiles.has(uri) && readDisk(event.document) === event.document.getText())
    if (diskReload) knownDiskContents.set(uri, event.document.getText())
    const reload = documentClients.every((client) => client.diskSync.has(uri)) && diskReload

    for (let client of documentClients) {
        mutex
            .runExclusive(() => {
                let document = event.document

                // For some reason we get multiple events per edit caused by us.
                // Let's actively skip the empty ones to make debugging output below less noisy.
                if (event.contentChanges.length === 0) {
                    if (document.isDirty === false) {
                        debug("Ignoring empty docChange. (probably saving...)")
                    }
                    return
                }

                const uri = document.uri.toString()

                let revision = client.ot_states[uri].revision

                let edits = vsCodeChangeEventToTeamtypeEdits(client, event)

                for (const theEdit of edits) {
                    // interestingly this seems to block when it can't send
                    client.connection.sendRequest(reload ? reloadType : editType, theEdit).catch((e) => {
                        vscode.window.showErrorMessage(
                            `Error while sending edit to Teamtype daemon: ${e}. This is probably a bug in the VS Code plugin.`,
                        )
                    })
                    revision.editor += 1

                    debug(`sent edit for dR ${revision.daemon} (having edR ${revision.editor})`)
                }

                // TODO: Make this more efficient by replacing only the changed lines.
                // The challenge with that is that we need to compute how many lines are
                // left after the edit.
                updateContents(client, document)

                // Attempt auto-save to avoid the situation where one user closes a modified
                // document without saving, which will cause VS Code to undo the dirty changes.
                // If the document is empty, don't save - this will trigger a
                // "The content of the file is newer." warning.
                if (document.getText() !== "") {
                    saveDocument(document)
                }
            })
            .catch((e: Error) => {
                vscode.window.showErrorMessage(`Error while sending edit to Teamtype daemon: ${e}`)
            })
    }
}

function processSelection(event: vscode.TextEditorSelectionChangeEvent) {
    for (let client of clientsForDocument(event.textEditor.document)) {
        let uri = event.textEditor.document.uri.toString()
        let content = client.ot_states[uri].content
        let ranges = event.selections.map((s) => {
            return vsCodeRangeToTeamtypeRange(content, s)
        })
        client.connection.sendNotification(cursorType, {uri, ranges})
    }
}

function vsCodeChangeEventToTeamtypeEdits(client: Client, event: vscode.TextDocumentChangeEvent): Edit[] {
    let document = event.document
    let uri = document.uri.toString()

    let ot_state = client.ot_states[uri]
    let revision = ot_state.revision

    let content = ot_state.content
    let edits = []

    for (const change of event.contentChanges) {
        let delta = vsCodeChangeToTeamtypeDelta(content, change)
        let theEdit: Edit = {uri, revision: revision.daemon, delta: [delta]}
        edits.push(theEdit)
    }
    return edits
}

function vsCodeChangeToTeamtypeDelta(content: string[], change: vscode.TextDocumentContentChangeEvent): Delta {
    return {
        range: vsCodeRangeToTeamtypeRange(content, change.range),
        replacement: change.text,
    }
}

function showCursorNotification() {
    vscode.window.showInformationMessage(getCursorInfo(), {modal: true})
}

export function activate(context: vscode.ExtensionContext) {
    debug("Teamtype extension activated!")

    configurations = vscode.workspace.getConfiguration("teamtype").get<{[key: string]: Configuration}>("configs", {})

    context.subscriptions.push(
        vscode.workspace.onDidSaveTextDocument((document) => {
            const documentClients = clientsForDocument(document)
            if (documentClients.length === 0) return
            const content = readDisk(document)
            if (content === undefined) return
            knownDiskContents.set(document.uri.toString(), content)
            for (const client of documentClients) {
                if (!client.diskSync.has(document.uri.toString())) continue
                void client.connection
                    .sendRequest(savedType, {
                        uri: document.uri.toString(),
                        content,
                    })
                    .catch(debug)
            }
        }),
        vscode.workspace.onWillSaveTextDocument((event) => {
            event.waitUntil(
                Promise.all(
                    clientsForDocument(event.document)
                        .filter((client) => client.diskSync.has(event.document.uri.toString()))
                        .map((client) =>
                            client.connection
                                .sendRequest(savingType, {
                                    uri: event.document.uri.toString(),
                                })
                                .catch(debug),
                        ),
                ).then(() => mutex.runExclusive(() => {})),
            )
        }),
        vscode.workspace.onDidChangeTextDocument(processUserEdit),
        vscode.workspace.onDidOpenTextDocument(processUserOpen),
        vscode.workspace.onDidCloseTextDocument(processUserClose),
        vscode.window.onDidChangeTextEditorSelection(processSelection),
        vscode.window.onDidChangeActiveTextEditor(drawCursors),
        vscode.window.onDidChangeActiveTextEditor((editor) => {
            if (editor) saveDocument(editor.document)
        }),
        vscode.commands.registerCommand("teamtype.showCursors", showCursorNotification),
    )

    openCurrentTextDocuments()

    debug("End of activation")
}

export function deactivate() {
    clients.forEach((client) => {
        client.connection.dispose()
        client.process.kill()
    })
    clients = []
    knownDiskContents.clear()
    reloadingFiles.clear()
    pendingSaves.clear()
}

function debug(text: string) {
    if (process.env.TEAMTYPE_DEBUG) console.log(Date.now() - t0 + " " + text)
}

function die(text: string): never {
    vscode.window.showErrorMessage(text)
    throw new Error(text)
}

function updateContents(client: Client, document: vscode.TextDocument) {
    client.ot_states[document.uri.toString()].content = getLines(document)
}

function getLines(document: vscode.TextDocument): string[] {
    let lines = new Array(document.lineCount)
    for (let line = 0; line < document.lineCount; line++) {
        lines[line] = document.lineAt(line).text
    }
    return lines
}
