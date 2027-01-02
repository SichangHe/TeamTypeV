// SPDX-FileCopyrightText: 2024 blinry <mail@blinry.org>
// SPDX-FileCopyrightText: 2024 zormit <nt4u@kpvn.de>
//
// SPDX-License-Identifier: AGPL-3.0-or-later

import * as vscode from "vscode"
import * as path from "path"
import * as fs from "fs"

import {setCursor, getCursorInfo, drawCursors} from "./cursor"
import {fileKey} from "./fileKey"
import {Change, History} from "./history"
import {BOM, Delta, Host, Position, Session, Tab} from "./session"
import {disposeStatus, join, offerRestart, resolveLocalCommand, restart, share, showStatus} from "./start"

interface Range {
    start: Position
    end: Position
}

interface CursorFromDaemon {
    userid: string
    name?: string
    uri: string
    ranges: Range[]
}

interface Configuration {
    cmd: string[]
    rootMarkers: string[]
}

let configurations: {[name: string]: Configuration} = {}
const sessions = new Map<string, Session>()
/** The shared tabs, by the URI of their file. */
const tabs = new Map<string, Tab>()
/** Shared tabs that the client refused or stopped sharing, to be shared again at their next save. */
const unshared = new Map<string, {name: string; directory: string}>()
/** By URI, the last text that a tab that the daemon does not share is known to have from its file. */
const commonTexts = new Map<string, string>()
/** The folders for which it was said that no daemon runs, until one does. */
const toldDown = new Set<string>()
const histories = new WeakMap<vscode.TextDocument, History>()
/** An undo or redo under way, which its change event is not to be taken as typing. */
let pendingStep: {document: vscode.TextDocument; kind: "undo" | "redo"; content: string; done: boolean} | null = null
/** The names of the tabs by URI, which outlive the window: VS Code brings unsaved texts back. */
let workspaceState: vscode.Memento
const KEPT_TABS = "tabs"
/** For each kept tab, the activations in a row that ended before VS Code showed it. */
const AWAITED_TABS = "awaited"

function keptTabs(): {[uri: string]: string} {
    return workspaceState.get<{[uri: string]: string}>(KEPT_TABS, {})
}

function keepTab(uri: string, name: string | undefined) {
    const kept = {...keptTabs()}
    if (name === undefined) delete kept[uri]
    else kept[uri] = name
    workspaceState.update(KEPT_TABS, kept)
}

/** Forgets kept tabs that 2 activations did not show: what their journals still hold is then sent. */
function awaitKeptTabs() {
    const awaited = workspaceState.get<{[uri: string]: number}>(AWAITED_TABS, {})
    const counts: {[uri: string]: number} = {}
    for (const uri of Object.keys(keptTabs())) {
        if (awaited[uri] >= 2) keepTab(uri, undefined)
        else counts[uri] = (awaited[uri] ?? 0) + 1
    }
    workspaceState.update(AWAITED_TABS, counts)
}

/** VS Code shows the tab of `uri`, so it is awaited no longer. */
function shown(uri: string) {
    const awaited = {...workspaceState.get<{[uri: string]: number}>(AWAITED_TABS, {})}
    delete awaited[uri]
    workspaceState.update(AWAITED_TABS, awaited)
}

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

// Apply given TextEdits to content of the TextDocument, and return the resulting content.
export function contentAfterEdits(document: vscode.TextDocument, edits: vscode.TextEdit[]): string {
    const content = document.getText()

    // Precompute offsets (from the original document) and keep original index
    const editsWithOffsets = edits.map((e, i) => ({
        start: document.offsetAt(e.range.start),
        end: document.offsetAt(e.range.end),
        newText: e.newText,
        index: i,
    }))

    // Sort by start offset, then by end offset.
    // Reason: If two edits are "replace character 0-0 with xxx" and "replace character 0-1 with nothing",
    // they don't overlap, but the intended resulting edit should NOT remove the first x of xxx, it should
    // remove a character from the original content.
    // Equal ranges (two insertions at one point) keep the order given.
    editsWithOffsets.sort((a, b) => a.start - b.start || a.end - b.end || a.index - b.index)

    // 1 pass, however many edits: a patch that joins what an editor missed has thousands.
    let result = ""
    let done = 0
    for (const edit of editsWithOffsets) {
        result += content.slice(done, edit.start) + edit.newText
        done = edit.end
    }

    return result + content.slice(done)
}

function hasLoneCarriageReturn(text: string): boolean {
    return /\r(?!\n)/.test(text)
}

/** `at` lies between the CR and the LF of a line break. VS Code has no position there; the daemon has. */
function insideLineBreak(chars: string[], at: number): boolean {
    return at > 0 && at < chars.length && chars[at - 1] === "\r" && chars[at] === "\n"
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
    // Reverted only if it must be, as the command takes whichever editor is in front by then.
    if (original.isDirty) {
        await vscode.window.showTextDocument(original, {preview: false})
        await vscode.commands.executeCommand("workbench.action.revertAndCloseActiveEditor")
    }
    const tabs = vscode.window.tabGroups.all
        .flatMap((group) => group.tabs)
        .filter(
            (tab) => tab.input instanceof vscode.TabInputText && tab.input.uri.toString() === original.uri.toString(),
        )
    if (tabs.length && !(await vscode.window.tabGroups.close(tabs))) {
        throw new Error("TeamTypeV could not close the read-only native tabs; sharing has not started")
    }
}

function protocolUri(document: vscode.TextDocument): string {
    return fileKey(document.uri.with({scheme: "file"}).toString())
}

function documentForUri(uri: string): vscode.TextDocument | undefined {
    return vscode.workspace.textDocuments.find((doc) => doc.uri.scheme === "teamtypev" && protocolUri(doc) === uri)
}

function tabOf(document: vscode.TextDocument): Tab | undefined {
    const tab = document.uri.scheme === "teamtypev" ? tabs.get(protocolUri(document)) : undefined
    return tab?.document === document ? tab : undefined
}

/** The text of the file, its BOM included, or `undefined`. */
function diskText(file: string): string | undefined {
    try {
        return fs.readFileSync(file, "utf8")
    } catch {
        return undefined
    }
}

/** VS Code keeps a BOM out of the text of a `file:` document; so do shared tabs. */
function withoutBom(bytes: Uint8Array): Uint8Array {
    return bytes[0] === 0xef && bytes[1] === 0xbb && bytes[2] === 0xbf ? bytes.subarray(3) : bytes
}

const host: Host = {
    toEdits: (document, delta) => teamtypevDeltasToVSCodeTextEdits(document, delta),
    predicted: (document, edits) => contentAfterEdits(document, edits),
    changed(document, changes: Change[], after, isLocal) {
        const history = histories.get(document)
        if (!isLocal) return history?.remote(changes, after)
        if (pendingStep?.document === document && !pendingStep.done && pendingStep.content === after) {
            history?.done(pendingStep.kind)
            pendingStep.done = true
        } else history?.local(changes, after)
    },
    cursor: (cursor) => processCursorFromDaemon({...cursor, uri: fileKey(cursor.uri)}),
    status(up, directory) {
        showStatus(up, directory)
        if (up) toldDown.delete(directory)
        else if (!toldDown.has(directory)) {
            toldDown.add(directory)
            offerRestart(directory)
        }
    },
    keep: (uri, name) => keepTab(uri, name),
    stopped(tab, why) {
        const file = vscode.Uri.parse(tab.uri).fsPath
        for (const [key, session] of sessions) {
            if (session !== tab.session) continue
            const [name, directory] = key.split("\0")
            unshared.set(tab.uri, {name, directory})
        }
        tabs.delete(tab.uri)
        // What the daemon wrote of this tab is not another's.
        if (diskText(file) === tab.text()) commonTexts.set(tab.uri, tab.text())
        if (tab.isShared) {
            vscode.window.showWarningMessage(
                `TeamTypeV: ${file} is no longer shared: ${why}. Save writes it as an ordinary file and tries to share it again.`,
            )
        } else vscode.window.showInformationMessage(`TeamTypeV: ${file} is not shared: ${why}`)
    },
}

function sessionFor(name: string, directory: string): Session {
    const key = `${name}\0${directory}`
    let session = sessions.get(key)
    if (!session) {
        // The journals of kept tabs are not to be sent by themselves: VS Code may bring their unsaved
        // texts back. After it was killed, it shows some of these tabs only later.
        const names = Object.entries(keptTabs()).flatMap(([uri, kept]) =>
            path.relative(directory, vscode.Uri.parse(uri).fsPath).startsWith("..") ? [] : [kept],
        )
        const command = resolveLocalCommand(configurations[name].cmd)
        session = new Session(command, directory, host, names)
        sessions.set(key, session)
    }
    return session
}

/** Shares `text` as the tab of the file at `uri`. */
function shareTab(name: string, directory: string, uri: string, text: string, restored?: string): Tab {
    const file = vscode.Uri.parse(uri).fsPath
    const disk = diskText(file)
    if (disk !== undefined) commonTexts.set(uri, disk)
    unshared.delete(uri)
    shown(uri)
    const kept = keptTabs()[uri]
    const tab = sessionFor(name, directory).share(uri, text, disk?.startsWith(BOM) ?? false, restored)
    if (restored === undefined && kept !== undefined) tab.session.forget(kept)
    tabs.set(uri, tab)
    return tab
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
// without saving takes nothing back from a daemon, as `readFile` then gives the tab its own text.
// 🧑 "their save just tells teamtype to write"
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
        const shared = sharedContents.get(uri.toString())
        if (shared) return shared
        // VS Code reads an open document again to revert it, as at "Don't Save". With a daemon, which
        // has its text, it stays; without one, what is not thrown away is what the file has.
        const keeps = document && (tabs.get(protocolUri(document))?.session.isUp || !fs.existsSync(uri.fsPath))
        return keeps ? Buffer.from(document.getText(), "utf8") : withoutBom(fs.readFileSync(uri.fsPath))
    }
    async writeFile(uri: vscode.Uri): Promise<void> {
        const document = vscode.workspace.textDocuments.find((doc) => doc.uri.toString() === uri.toString())
        if (!document) throw vscode.FileSystemError.FileNotFound(uri)
        const key = protocolUri(document)
        const tab = tabOf(document)
        const refuse = (why: string) => vscode.FileSystemError.Unavailable(`TeamTypeV: not saved: ${why}`)
        if (tab?.isShared) {
            try {
                await tab.save()
            } catch (error) {
                throw refuse((error as Error).message)
            } finally {
                tab.release()
            }
            return
        }
        // Not shared, as no daemon has had it yet: the plugin writes the file, if that loses nothing.
        const bom = diskText(uri.fsPath)?.startsWith(BOM) || tab?.bom
        const text = (bom ? BOM : "") + document.getText()
        const disk = diskText(uri.fsPath)
        if (disk !== undefined && disk !== text && disk !== commonTexts.get(key)) {
            throw refuse("the file has changed on disk. Copy your text, then close this tab and reopen the file")
        }
        const again = tab ? sessionOf(tab) : unshared.get(key)
        fs.writeFileSync(uri.fsPath, text)
        // What the client has of this tab is in the file from now on.
        tab?.session.close(tab, true)
        tabs.delete(key)
        commonTexts.set(key, text)
        if (again) shareTab(again.name, again.directory, key, document.getText()).attach(document)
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

function sessionOf(tab: Tab): {name: string; directory: string} | undefined {
    for (const [key, session] of sessions) {
        if (session !== tab.session) continue
        const [name, directory] = key.split("\0")
        return {name, directory}
    }
}

async function activateConfigForTextDocument(name: string, document: vscode.TextDocument, directory: string) {
    const isShared = document.uri.scheme === "teamtypev"
    const key = document.uri.toString()
    if (opening.has(key)) return
    opening.add(key)
    try {
        if (isShared) joinSharedDocument(name, document, directory)
        else await openSharedDocument(name, document, directory)
    } catch (error) {
        vscode.window.showErrorMessage(`TeamTypeV could not transfer this file: ${error}`)
    } finally {
        opening.delete(key)
    }
}

/**
 * Shares a shared tab that no session holds: VS Code restored it after a reload, reopened it, or
 * closed and opened it to change its language. One with unsaved text is brought back from a tab of
 * an earlier time, whose journal the client has, or had.
 */
function joinSharedDocument(name: string, document: vscode.TextDocument, directory: string) {
    const uri = protocolUri(document)
    if (tabOf(document)) return
    const held = tabs.get(uri)
    if (held?.document?.isClosed) return held.attach(document, -1)
    const kept = keptTabs()[uri]
    // After VS Code was killed, a text that it brought back is not yet said to be unsaved.
    const disk = diskText(document.uri.fsPath)?.replace(BOM, "")
    const isBrought = document.isDirty || (kept !== undefined && disk !== document.getText())
    const restored = isBrought ? (kept ?? "none") : undefined
    shareTab(name, directory, uri, document.getText(), restored).attach(document)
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
    const uri = protocolUri(document)
    const existing = documentForUri(uri)
    if (existing && tabOf(existing)) {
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
    try {
        const onDisk = new TextDecoder("utf-8", {fatal: true}).decode(fs.readFileSync(original.uri.fsPath))
        // VS Code ends a line at a lone CR; the daemon, Neovim and Emacs do not. Positions would disagree.
        if (hasLoneCarriageReturn(onDisk) || hasLoneCarriageReturn(original.getText())) {
            throw new Error(
                "the file contains a carriage return (CR) not followed by a line feed, which editors count differently",
            )
        }
        await prepareNativeHandoff(original)
    } catch (error) {
        vscode.window.showErrorMessage(`TeamTypeV cannot share this file: ${error}`)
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
        const tab = shareTab(name, directory, uri, initialContent)
        // The tab appears once the daemon has it, if one runs: what is typed before could not be told apart.
        await tab.session.settled(tab)
        sharedContents.set(sharedUri.toString(), Buffer.from(initialContent, "utf8"))
        document = await vscode.workspace.openTextDocument(sharedUri)
        sharedContents.delete(sharedUri.toString())
        const version = document.version
        if (document.getText() !== transferredContent) {
            const transfer = new vscode.WorkspaceEdit()
            transfer.replace(sharedUri, new vscode.Range(0, 0, document.lineCount, 0), transferredContent)
            if (!(await vscode.workspace.applyEdit(transfer))) {
                throw new Error("Could not copy the native edits; the original remains open and read-only")
            }
        }
        if (original.version !== transferredVersion) {
            tab.session.close(tab, true)
            tabs.delete(uri)
            vscode.window.showErrorMessage(
                "TeamTypeV: the native document changed during transfer. Its edits remain in the read-only native tab; sharing has not started.",
            )
            return
        }
        // The copy is nothing to take back.
        startHistory(document)
        await closeNativeDocument(original)
        tab.attach(document, version)
        await vscode.window.showTextDocument(document, {preview: false})
    } finally {
        opening.delete(sharedUri.toString())
    }
}

async function processUserOpen(document: vscode.TextDocument) {
    rememberNativeCleanContent(document)
    // Ignore documents using the git: scheme, which is used by VS Code's Git integration.
    if (document.uri.scheme !== "file" && document.uri.scheme !== "teamtypev") {
        return
    }
    if (document.uri.scheme === "file" && (await isBeingRenamed(document.uri.fsPath))) return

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

function processUserClose(document: vscode.TextDocument) {
    const tab = tabOf(document)
    if (document.uri.scheme !== "teamtypev") return
    const uri = protocolUri(document)
    unshared.delete(uri)
    // A tab without unsaved text comes back from its file.
    // Closed with unsaved text, as to change its language: it is opened again at once, and nothing
    // of it was thrown away, which "Don't Save" does first.
    if (document.isDirty) return
    keepTab(uri, undefined)
    if (!tab) return
    tab.session.close(tab)
    tabs.delete(uri)
}

// NOTE: We might get multiple events per document.version,
// as the _state_ of the document might change (like isDirty).
function processUserEdit(event: vscode.TextDocumentChangeEvent) {
    rememberNativeChange(event)
    const held = tabOf(event.document)
    if (held) dropReverted(held, event.document)
    if (event.contentChanges.length === 0) return
    // The tab shared anew, if the old one was dropped.
    const tab = tabOf(event.document)
    if (tab) return tab.onChange(event)
    if (event.document.uri.scheme !== "teamtypev") return
    host.changed(event.document, changesOfEvent(event), event.document.getText(), true)
}

/**
 * A text that was typed and is now that of the file again, without a daemon: what the client has of
 * it is thrown away, so that no daemon gets it later.
 */
function dropReverted(tab: Tab, document: vscode.TextDocument) {
    if (document.isDirty || tab.session.isUp || tab.turn === 0) return
    if (diskText(document.uri.fsPath) !== (tab.bom ? BOM : "") + document.getText()) return
    const again = sessionOf(tab)!
    tab.session.close(tab, true)
    shareTab(again.name, again.directory, tab.uri, document.getText()).attach(document)
}

function changesOfEvent(event: vscode.TextDocumentChangeEvent): Change[] {
    return event.contentChanges.map((change) => ({
        start: change.rangeOffset,
        end: change.rangeOffset + change.rangeLength,
        text: change.text,
    }))
}

function startHistory(document: vscode.TextDocument) {
    if (document.uri.scheme === "teamtypev") histories.set(document, new History(document.getText()))
}

function getLines(document: vscode.TextDocument): string[] {
    let lines = new Array(document.lineCount)
    for (let line = 0; line < document.lineCount; line++) {
        lines[line] = document.lineAt(line).text
    }
    return lines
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
    const step = async () => {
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
            const workspaceEdit = new vscode.WorkspaceEdit()
            workspaceEdit.set(document.uri, edits)
            const worked = await vscode.workspace.applyEdit(workspaceEdit)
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
    }
    await (tabOf(document)?.then(step) ?? step())
}

async function processCursorFromDaemon(cursor: CursorFromDaemon) {
    const document = documentForUri(cursor.uri)
    try {
        let selections: vscode.DecorationOptions[] = []
        if (document) {
            const bom = tabs.get(cursor.uri)?.bom
            const shifted = (p: Position) =>
                bom && p.line === 0 ? {line: 0, character: Math.max(0, p.character - 1)} : p
            selections = cursor.ranges
                .map((r) => teamtypevRangeToVSCodeRange(document, {start: shifted(r.start), end: shifted(r.end)}))
                .map(vsCodeRangeToSelection)
                .map((s) => ({range: s, hoverMessage: cursor.name}))
        }
        setCursor(cursor.userid, cursor.name || "anonymous", document?.uri ?? vscode.Uri.parse(cursor.uri), selections)
    } catch {
        // If we couldn't convert teamtypevRangeToVSCodeRange, it's probably because
        // we received the cursor message before integrating the edits, typing at the end of a line.
        // In practice, this isn't a problem, as the cursor decoration is pushed to the back automatically.
        // TODO: Make the teamtypevRangeToVSCodeRange function still return a proper range?
    }
}

export function processSelection(event: vscode.TextEditorSelectionChangeEvent) {
    const tab = tabOf(event.textEditor.document)
    if (!tab?.isShared) return
    // 🧑 "handle the error the way the plugin handled such positions before, without crashing"
    try {
        // The document itself: a remote edit moves the cursor before the tab has its text.
        let content = getLines(event.textEditor.document)
        let ranges = event.selections.map((s) => {
            const range = vsCodeRangeToTeamtypevRange(content, s)
            for (const end of [range.start, range.end]) if (tab.bom && end.line === 0) end.character += 1
            return range
        })
        tab.session.notify("cursor", {tab: tab.name, ranges})
    } catch (e) {
        vscode.window.showErrorMessage(`Error while sending cursor to TeamTypeV daemon: ${e}`)
    }
}

function showCursorNotification() {
    vscode.window.showInformationMessage(getCursorInfo(), {modal: true})
}

/** One shared file under a rename by VS Code. */
interface Rename {
    old: vscode.Uri
    target: vscode.Uri
    /** The plugin closed its tab. */
    isClosed: boolean
    /** Closing it is over, whatever came of it. */
    isHandled: boolean
    isRenamed: boolean
    /** VS Code did not say in time that it renamed: taken as failed until it does. */
    isOverdue: boolean
    /** What the tab had, if it stays open. */
    keptText?: string
    timer?: ReturnType<typeof setTimeout>
    reopening?: Promise<void>
}
const renames = new Set<Rename>()
/**
 * How long after the plugin is done a rename counts as failed: VS Code says nothing of one that
 * fails. A slower one is still put right when VS Code says that it happened.
 */
const RENAME_WAIT_MS = 5000
/** VS Code opens the plain tabs of renamed files just before it says that it renamed. */
const DID_RENAME_WAIT_MS = 1000

/** The tabs on screen of shared documents. */
function sharedViews(): {view: vscode.Tab; uri: vscode.Uri}[] {
    return vscode.window.tabGroups.all
        .flatMap((group) => group.tabs)
        .flatMap((view) =>
            view.input instanceof vscode.TabInputText && view.input.uri.scheme === "teamtypev"
                ? [{view, uri: view.input.uri}]
                : [],
        )
}

/**
 * A shared tab is of 1 path: before its file is renamed it is saved and closed, and its new name is
 * opened after. One whose text the renamed file may lack stays open and shared, and the user is told.
 */
async function closeRenamed(event: vscode.FileWillRenameEvent) {
    const uris = new Map(sharedViews().map(({uri}) => [uri.toString(), uri]))
    await Promise.all(
        [...uris.values()].map(async (uri) => {
            for (const file of event.files) {
                const target = renamedPath(file, uri.fsPath)
                if (target === undefined) continue
                for (const earlier of renames) if (earlier.old.fsPath === uri.fsPath) forgetRename(earlier)
                const rename: Rename = {
                    old: vscode.Uri.file(uri.fsPath),
                    target: vscode.Uri.file(target),
                    isClosed: false,
                    isHandled: false,
                    isRenamed: false,
                    isOverdue: false,
                }
                renames.add(rename)
                return closeForRename(uri, rename)
            }
        }),
    )
}

/** Where the rename puts `file`, if it does. */
function renamedPath({oldUri, newUri}: {oldUri: vscode.Uri; newUri: vscode.Uri}, file: string): string | undefined {
    const inside = path.relative(oldUri.fsPath, file)
    return inside.startsWith("..") ? undefined : path.join(newUri.fsPath, inside)
}

async function closeForRename(uri: vscode.Uri, rename: Rename) {
    try {
        await closeShared(uri, rename)
    } finally {
        rename.isHandled = true
        // VS Code no longer waits for this once it has renamed.
        if (rename.isRenamed) await finishRename(rename)
        else rename.timer = setTimeout(() => noticeOverdueRename(rename), RENAME_WAIT_MS)
    }
}

async function closeShared(uri: vscode.Uri, rename: Rename) {
    const document = await vscode.workspace.openTextDocument(uri)
    const tab = tabOf(document)
    let isClosed = false
    try {
        // Nothing of others between the save and the close, or closing asks.
        await tab?.freeze()
        const wasUnsaved = document.isDirty
        // The new name gets the file as it is on disk. After the rename, a save writes the old one.
        if (wasUnsaved && !rename.isRenamed) await document.save()
        // VS Code waits only so long: the file may have moved while the save was under way.
        const isLate = wasUnsaved && rename.isRenamed
        const views = sharedViews().flatMap((v) => (v.uri.toString() === uri.toString() ? [v.view] : []))
        // Not reverted, and it leaves the session only once closed: closing asks if something was typed.
        isClosed = !document.isDirty && !isLate && (await vscode.window.tabGroups.close(views))
        if (isClosed && tab && tabs.get(tab.uri) === tab) {
            tab.session.close(tab)
            tabs.delete(tab.uri)
            keepTab(tab.uri, undefined)
        }
    } finally {
        rename.isClosed = isClosed
        if (!isClosed) {
            rename.keptText = (tab?.bom ? BOM : "") + document.getText()
            tab?.thaw()
        }
    }
}

/** VS Code renamed: says what became of the old file, and shares the new one. */
async function finishRename(rename: Rename) {
    const [old, now] = [rename.old.fsPath, rename.target.fsPath]
    // The tab of the old name that was opened again, as the rename seemed to have failed.
    if (rename.reopening) {
        await rename.reopening
        await closeShared(rename.old.with({scheme: "teamtypev"}), rename)
    }
    renames.delete(rename)
    if (!rename.isClosed) {
        const has = diskText(now) === rename.keptText
        vscode.window.showWarningMessage(
            `TeamTypeV: ${old} stays open under its old name. ` +
                (has ? `${now} has its text. ` : `${now} differs from it: copy over what it lacks. `) +
                (fs.existsSync(old)
                    ? `${old} was written again: delete it once you need it no more.`
                    : `${old} is written again when you save this tab, or when the daemon takes what it has not yet.`),
        )
    } else if (fs.existsSync(old)) {
        // As by "Save" in a dialog that closing showed, answered after the rename.
        vscode.window.showWarningMessage(
            `TeamTypeV: ${old} was written again after VS Code renamed it, so ${now} may lack your last changes. Copy them over, then delete ${old}.`,
        )
    }
    await openRenamedTab(rename.target)
}

/** No word of the rename: a tab that was closed for it is opened again. */
function noticeOverdueRename(rename: Rename) {
    rename.isOverdue = true
    if (!rename.isClosed) return
    if (fs.existsSync(rename.old.fsPath)) rename.reopening = openRenamedTab(rename.old)
    else if (fs.existsSync(rename.target.fsPath)) {
        renames.delete(rename)
        openRenamedTab(rename.target)
    }
}

function forgetRename(rename: Rename) {
    clearTimeout(rename.timer)
    renames.delete(rename)
}

/** Whether VS Code opens `file` as part of a rename, which shares it here once it is done. */
async function isBeingRenamed(file: string): Promise<boolean> {
    const rename = [...renames].find((rename) => rename.target.fsPath === file)
    if (!rename) return false
    if (!rename.isOverdue) return true
    // Taken as failed: a file of this name is the user's, unless the old one has just gone.
    if (fs.existsSync(rename.old.fsPath)) return false
    await new Promise((resolve) => setTimeout(resolve, DID_RENAME_WAIT_MS))
    if (!renames.has(rename) || rename.isRenamed) return true
    forgetRename(rename)
    return false
}

/** Opens the new name as a shared tab, with no step through a `file:` one, which would need the focus. */
async function openRenamedTab(file: vscode.Uri) {
    const markers = Object.values(configurations).flatMap((configuration) => configuration.rootMarkers)
    const isInside = markers.some((marker) => findMarkerDirectory(path.dirname(file.fsPath), marker))
    const uri = isInside ? file.with({scheme: "teamtypev"}) : file
    const document = await vscode.workspace.openTextDocument(uri)
    await vscode.window.showTextDocument(document, {preview: false})
    // VS Code may still hold the document of an earlier time, and then does not say that it opens.
    await processUserOpen(document)
    if (isInside) {
        const views = vscode.window.tabGroups.all.flatMap((group) => group.tabs)
        await vscode.window.tabGroups.close(
            views.filter(
                (view) =>
                    !view.isDirty &&
                    view.input instanceof vscode.TabInputText &&
                    view.input.uri.toString() === file.toString(),
            ),
        )
    }
    if (!isInside) vscode.window.showInformationMessage(`TeamTypeV: ${file.fsPath} is outside the project: not shared`)
}

async function openRenamed({files}: vscode.FileRenameEvent) {
    const done = [...renames].filter((rename) =>
        files.some((file) => renamedPath(file, rename.old.fsPath) === rename.target.fsPath),
    )
    for (const rename of done) {
        rename.isRenamed = true
        clearTimeout(rename.timer)
    }
    for (const rename of done) if (rename.isHandled) await finishRename(rename)
}

export function activate(context: vscode.ExtensionContext) {
    // 🧑 "Treat us as a separate project."
    configurations = vscode.workspace.getConfiguration("teamtypev").get<{[key: string]: Configuration}>("configs", {})
    workspaceState = context.workspaceState
    awaitKeptTabs()

    context.subscriptions.push(
        vscode.workspace.registerFileSystemProvider("teamtypev", new SharedFileSystem(), {isCaseSensitive: true}),
        vscode.workspace.onDidChangeTextDocument(processUserEdit),
        vscode.workspace.onDidOpenTextDocument((document) => {
            startHistory(document)
            return processUserOpen(document)
        }),
        vscode.workspace.onDidCloseTextDocument(processUserClose),
        vscode.workspace.onWillSaveTextDocument((event) => tabOf(event.document)?.hold()),
        vscode.workspace.onWillRenameFiles((event) => event.waitUntil(closeRenamed(event))),
        vscode.workspace.onDidRenameFiles(openRenamed),
        vscode.window.onDidChangeTextEditorSelection(processSelection),
        vscode.window.onDidChangeActiveTextEditor(drawCursors),
        vscode.commands.registerCommand("teamtypev.showCursors", showCursorNotification),
        vscode.commands.registerCommand("teamtypev.undo", () => stepHistory("undo")),
        vscode.commands.registerCommand("teamtypev.redo", () => stepHistory("redo")),
        vscode.commands.registerCommand("teamtypev.share", share),
        vscode.commands.registerCommand("teamtypev.join", join),
        vscode.commands.registerCommand("teamtypev.restart", (directory: string) => restart(directory)),
    )

    vscode.workspace.textDocuments.forEach(startHistory)
    vscode.workspace.textDocuments.map(processUserOpen)
    // Tabs with unsaved text that are not in front: VS Code loads them only once they are.
    for (const tab of vscode.window.tabGroups.all.flatMap((group) => group.tabs)) {
        const input = tab.input
        if (tab.isDirty && input instanceof vscode.TabInputText && input.uri.scheme === "teamtypev") {
            vscode.workspace.openTextDocument(input.uri)
        }
    }
}

export async function deactivate() {
    disposeStatus()
    await Promise.all([...sessions.values()].map((session) => session.end()))
}
