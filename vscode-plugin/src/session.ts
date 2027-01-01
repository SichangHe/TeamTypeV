// SPDX-FileCopyrightText: 2026 Sichang He
//
// SPDX-License-Identifier: AGPL-3.0-or-later

/**
 * The plugin's part of one editor session (docs/editor-session.md): `teamtypev client --session` keeps
 * what the daemon knows. Here, a change is reported as the whole text, a patch is applied only when
 * nothing newer is unreported, and a new client is told the counts and the text.
 */
import * as vscode from "vscode"
import * as cp from "child_process"
import * as rpc from "vscode-jsonrpc/node"
import {Change} from "./history"

export interface Position {
    line: number
    character: number
}

export interface Delta {
    range: {start: Position; end: Position}
    replacement: string
}

export interface Cursor {
    userid: string
    name?: string
    uri: string
    ranges: Delta["range"][]
}

interface Patch {
    tab: string
    turn: number
    delta: Delta[]
}

export const BOM = "\ufeff"

const SAVE_WAIT_MS = 16000
/** For the next saves once one found the daemon not answering: saving all waits once. */
const HUNG_WAIT_MS = 1000
const PROBE_WAIT_MS = 2000
/** How long others' text waits for the save participants, such as a formatter, and a `writeFile`. */
const HOLD_MS = 5000
/** A daemon that is back within this time was restarting: nothing to say. */
const DOWN_MESSAGE_MS = 3000
/** How long a new tab waits for the daemon before it appears all the same. */
const OPENED_WAIT_MS = 3000
/**
 * How long an ending client may take to read what was reported. The next window's client, which VS
 * Code starts within a second or so, cannot take a journal that this one still holds.
 */
const END_WAIT_MS = 300
const MAX_REJECTED = 5
const RESTARTS_PER_MINUTE = 3

/** What the session asks of the rest of the plugin. */
export interface Host {
    toEdits(document: vscode.TextDocument, delta: Delta[]): vscode.TextEdit[]
    predicted(document: vscode.TextDocument, edits: vscode.TextEdit[]): string
    /** The editor changed the text: as the user's `local` change, or as others'. */
    changed(document: vscode.TextDocument, changes: Change[], after: string, isLocal: boolean): void
    cursor(params: Cursor): void
    /** `true`: a daemon runs; `false`: none does, for long enough to say so. */
    status(up: boolean, directory: string): void
    /** The client has the journal of `tab`. */
    keep(uri: string, tab: string): void
    /** The tab is no longer shared, for `why`. */
    stopped(tab: Tab, why: string): void
}

interface Applying {
    events: {version: number; changes: Change[]; content: string}[]
}

/** The session of one shared tab. */
export class Tab {
    turn = 0
    seen = 0
    document: vscode.TextDocument | undefined
    /** The `version` of the document that the client has the text of. */
    reported = -1
    /** The daemon shares it. Until then, nothing is reported. */
    isShared = false
    readonly opened: Promise<void>
    resolveOpened = () => {}
    /** Patches that wait for the document, or for a save to end its participants. */
    held: Patch[] = []
    holding: ReturnType<typeof setTimeout> | undefined
    /** Others' text waits until `thaw`, so that nothing makes the document unsaved. */
    private isFrozen = false
    /** The daemon's latest patch until the document has it, or the one that comes in its stead. */
    private awaited: Patch | undefined
    /** Others' cursors that came behind it, by user: they are placed again once it is there. */
    private cursorsBehind = new Map<string, Cursor>()
    /** What is under way in this tab: 1 thing at a time. */
    chain: Promise<unknown> = Promise.resolve()
    private applying: Applying | undefined
    private nRejected = 0

    constructor(
        readonly session: Session,
        readonly name: string,
        readonly uri: string,
        /** The text of `open`. */
        public openedWith: string,
        readonly bom: boolean,
        readonly restored: string | undefined,
    ) {
        this.opened = new Promise((resolve) => (this.resolveOpened = resolve))
    }

    /** The text as the daemon shares it. */
    text(): string {
        const text = this.document ? (this.bom ? BOM : "") + this.document.getText() : this.openedWith
        return wellFormed(text)
    }

    /** `version` is that of the document whose text `open` had. */
    attach(document: vscode.TextDocument, version = document.version) {
        this.document = document
        this.reported = version
        this.report()
        this.release()
    }

    /** Gives the client the text if it changed since the last report, or if `evenUnchanged`. */
    report(evenUnchanged = false, point?: Position) {
        const document = this.document
        // Also before the daemon shares it: the client's journal then has what a restart brings back.
        if (!document || this.applying) return
        if (document.version === this.reported && !evenUnchanged) return
        // Those that wait were made before this: the daemon sends them again.
        this.turn += 1
        this.reported = document.version
        this.held = []
        this.session.notify("change", {tab: this.name, text: this.text(), point})
    }

    /** A change of the document that is not of its dirty state alone. */
    onChange(event: vscode.TextDocumentChangeEvent) {
        const document = event.document
        const changes = event.contentChanges.map((change) => ({
            start: change.rangeOffset,
            end: change.rangeOffset + change.rangeLength,
            text: change.text,
        }))
        if (this.applying) {
            this.applying.events.push({version: document.version, changes, content: document.getText()})
            return
        }
        this.session.host.changed(document, changes, document.getText(), true)
        this.report(false, this.pointAfter(event))
    }

    /** Where the new text of a change ends, which tells which of equal characters is new. */
    private pointAfter(event: vscode.TextDocumentChangeEvent): Position | undefined {
        const change = event.contentChanges[0]
        if (event.contentChanges.length !== 1) return
        const end = event.document.positionAt(change.rangeOffset + change.text.length)
        const before = event.document.lineAt(end.line).text.slice(0, end.character)
        return {line: end.line, character: Array.from(before).length + (this.bom && end.line === 0 ? 1 : 0)}
    }

    onCursor(cursor: Cursor) {
        this.session.host.cursor(cursor)
        if (this.awaited) this.cursorsBehind.set(cursor.userid, cursor)
    }

    onPatch(patch: Patch) {
        this.awaited = patch
        this.held.push(patch)
        if (!this.holding) this.release()
    }

    /** Holds others' text until `release`, but not for long: the save may never come. */
    hold() {
        clearTimeout(this.holding)
        this.holding = setTimeout(() => this.release(), HOLD_MS)
    }

    /** Holds others' text until `thaw`. Resolves once the text already on its way is in. */
    async freeze() {
        this.isFrozen = true
        await this.chain
    }

    thaw() {
        this.isFrozen = false
        this.release()
    }

    release() {
        clearTimeout(this.holding)
        this.holding = undefined
        if (!this.document || this.isFrozen) return
        for (const patch of this.held.splice(0)) this.then(() => this.apply(patch))
    }

    then<T>(action: () => T | Promise<T>): Promise<T> {
        const result = this.chain.then(action)
        this.chain = result.catch((error) => console.error("TeamTypeV", error))
        return result
    }

    private async apply(patch: Patch) {
        const document = this.document!
        if (!this.session.has(this) || patch.turn !== this.turn) return
        if (document.version !== this.reported) return this.report()
        // The daemon counts the BOM, which the document does not have, as a character of the first line.
        const shifted = (p: Position) =>
            this.bom && p.line === 0 ? {line: 0, character: Math.max(0, p.character - 1)} : p
        const delta = patch.delta.map(({range, replacement}) => ({
            range: {start: shifted(range.start), end: shifted(range.end)},
            replacement,
        }))
        let worked = false
        let predicted = ""
        const version = document.version
        const applying: Applying = {events: []}
        try {
            const edits = this.session.host.toEdits(document, delta)
            predicted = this.session.host.predicted(document, edits)
            // VS Code refuses an edit that changes nothing.
            if (predicted === document.getText()) return this.applied(patch)
            const workspaceEdit = new vscode.WorkspaceEdit()
            workspaceEdit.set(document.uri, edits)
            this.applying = applying
            // Refused if the version moved.
            worked = await vscode.workspace.applyEdit(workspaceEdit)
        } catch (error) {
            console.error("TeamTypeV", error)
            // Thrown with the text in: unanswered, it would be reported as typed, and stand twice.
            const landed = applying.events[0]
            worked = landed?.version === version + 1 && landed.content === predicted
        } finally {
            this.applying = undefined
        }
        if (!this.session.has(this)) return
        if (worked) {
            this.applied(patch)
            this.reported = version + 1
        }
        const [first, ...rest] = applying.events
        const isOurs = worked && first?.version === version + 1
        if (isOurs) this.session.host.changed(document, first.changes, first.content, false)
        else if (worked) this.session.host.changed(document, [], predicted, false)
        for (const event of isOurs ? rest : applying.events) {
            this.session.host.changed(document, event.changes, event.content, true)
        }
        if (worked) {
            this.nRejected = 0
            // Something was typed meanwhile.
            if (document.getText() !== predicted) this.report(true)
            else this.reported = document.version
            return
        }
        if (document.version === version && ++this.nRejected > MAX_REJECTED) {
            return this.session.stop(this, "VS Code cannot apply what others changed")
        }
        // The patch comes again.
        this.report(true)
    }

    private applied(patch: Patch) {
        this.seen += 1
        this.session.notify("applied", {tab: this.name, seen: this.seen})
        if (patch !== this.awaited) return
        this.awaited = undefined
        for (const cursor of this.cursorsBehind.values()) this.session.host.cursor(cursor)
        this.cursorsBehind.clear()
    }

    /** Has the file written with the tab's text. Throws why not. */
    async save() {
        let hasRestarted = false
        for (let nDifferences = 0; this.session.has(this);) {
            await this.chain
            this.report()
            const connection = this.session.connection
            const waitMs = this.session.isHung ? HUNG_WAIT_MS : SAVE_WAIT_MS
            const answer = await this.session.request("save", {tab: this.name, text: this.text()}, waitMs)
            if (answer === "saved") return
            if (answer === "no answer") {
                // A client that answers has a daemon that does not.
                if ((await this.session.request("save", {tab: ""}, PROBE_WAIT_MS)) !== "no answer") {
                    this.session.isHung = true
                    throw new Error("the TeamTypeV daemon does not answer. What you typed is kept")
                }
                if (hasRestarted) throw new Error("`teamtypev client` does not answer")
                hasRestarted = true
                await this.session.restart(connection)
            } else if (answer !== "lost") {
                if (!answer.includes("the texts differ") || ++nDifferences > 3) throw new Error(answer)
                this.report(true)
            } else {
                if (hasRestarted) throw new Error("`teamtypev client` ended")
                hasRestarted = true
                await this.session.restart(connection)
            }
        }
        throw new Error("it is no longer shared")
    }
}

/** One `teamtypev client --session`, of 1 configuration and folder, and its tabs. */
export class Session {
    connection!: rpc.MessageConnection
    private process!: cp.ChildProcess
    private tabs = new Map<string, Tab>()
    /** The daemon answered no save. */
    isHung = false
    isUp: boolean | undefined
    private isAnswered = false
    private isEnding = false
    private restarts: number[] = []
    private downMessage: ReturnType<typeof setTimeout> | undefined

    constructor(
        readonly command: string[],
        readonly directory: string,
        readonly host: Host,
        /** The tabs of this folder that VS Code brought back with unsaved text. */
        private readonly restoredNames: string[],
    ) {
        this.start()
    }

    private start() {
        const command = this.command.includes("--session") ? this.command : [...this.command, "--session"]
        const child = cp.spawn(command[0], command.slice(1), {cwd: this.directory, stdio: ["pipe", "pipe", "ignore"]})
        const connection = rpc.createMessageConnection(
            new rpc.StreamMessageReader(child.stdout!),
            new rpc.StreamMessageWriter(child.stdin!),
        )
        this.process = child
        this.connection = connection
        this.isAnswered = false
        this.isHung = false
        child.stdin!.on("error", () => {})
        child.on("error", (error) => {
            vscode.window.showErrorMessage(
                `TeamTypeV could not run its program "${command[0]}": ${error.message}. Install TeamTypeV, or put the program's full path in the setting "teamtypev.configs", then reopen the file.`,
            )
            this.giveUp("its program cannot be run")
        })
        child.on("exit", () => this.ended(connection))
        connection.onError(() => {})
        connection.onNotification((method: string, params: any) => {
            // All that still comes from an ended client is ignored.
            if (this.connection === connection) this.received(method, params)
        })
        connection.listen()
        const names = [...this.tabs.keys(), ...this.restoredNames]
        connection.sendRequest("hello", {pid: process.pid, resuming: names}).then(
            () => (this.isAnswered = true),
            () => {},
        )
    }

    private ended(connection: rpc.MessageConnection) {
        if (this.connection !== connection || this.isEnding) return
        connection.dispose()
        const now = Date.now()
        this.restarts = [...this.restarts.filter((at) => now - at < 60000), now]
        if (!this.isAnswered) return this.giveUp("`teamtypev client --session` did not start: update TeamTypeV")
        if (this.restarts.length > RESTARTS_PER_MINUTE) return this.giveUp("`teamtypev client` keeps ending")
        this.start()
        for (const tab of this.tabs.values()) {
            // They count as not applied: the next client sends what the buffer lacks.
            tab.held = []
            tab.then(() => this.open(tab))
        }
    }

    private giveUp(why: string) {
        this.isEnding = true
        for (const tab of [...this.tabs.values()]) this.stop(tab, why)
    }

    private open(tab: Tab) {
        // The client has nothing of it that a resume could be checked against.
        if (!tab.isShared && tab.turn === 0) {
            const {name, uri, restored} = tab
            this.notify("open", {tab: name, uri, text: wellFormed(tab.openedWith), restored})
            return
        }
        // The text holds all that was not reported.
        tab.reported = tab.document?.version ?? tab.reported
        const resume = {turn: tab.turn, seen: tab.seen}
        this.notify("open", {tab: tab.name, uri: tab.uri, text: tab.text(), resume})
    }

    /** Shares `text` of the file at `uri`: `restored` is the tab whose unsaved text VS Code brought back. */
    share(uri: string, text: string, bom: boolean, restored?: string): Tab {
        const name = `${process.pid.toString(16)}-${Date.now().toString(16)}${Math.floor(Math.random() * 0xffffff).toString(16)}`
        const tab = new Tab(this, name, uri, (bom ? BOM : "") + text, bom, restored)
        this.tabs.set(name, tab)
        this.open(tab)
        // No tab has this name, so the answer only tells that the client has read `open`: from then on,
        // it has the journal that a restart of VS Code is to name.
        this.request("save", {tab: ""}, SAVE_WAIT_MS).then((answer) => {
            if (answer !== "lost" && answer !== "no answer" && this.has(tab)) this.host.keep(uri, name)
        })
        return tab
    }

    /** No text brought back needs what `tab`, of an ended editor, left: it goes if all of it was sent. */
    forget(tab: string) {
        this.notify("close", {tab, drop: true})
    }

    /** Waits until the daemon shares `tab`, if one runs. */
    async settled(tab: Tab) {
        const deadline = Date.now() + OPENED_WAIT_MS
        while (!tab.isShared && this.has(tab) && this.isUp !== false && Date.now() < deadline) {
            await Promise.race([tab.opened, new Promise((resolve) => setTimeout(resolve, 50))])
        }
    }

    has(tab: Tab): boolean {
        return this.tabs.get(tab.name) === tab
    }

    get nTabs(): number {
        return this.tabs.size
    }

    notify(method: string, params: object) {
        if (this.isEnding) return
        // It throws once the client's end was seen; the next client is told the text.
        try {
            this.connection.sendNotification(method, params).catch(() => {})
        } catch {}
    }

    /** `saved`, the error that the client answers, or that it `lost` its connection, or gave `no answer`. */
    request(method: string, params: object, waitMs: number): Promise<string> {
        return new Promise((resolve) => {
            const timer = setTimeout(() => resolve("no answer"), waitMs)
            const done = (answer: string) => {
                clearTimeout(timer)
                resolve(answer)
            }
            const connection = this.connection
            if (this.isEnding) return done("lost")
            const closed = connection.onClose(() => done("lost"))
            connection
                .sendRequest(method, params)
                .then(
                    () => {
                        this.isHung = false
                        done("saved")
                    },
                    (error) => {
                        // Codes that `vscode-jsonrpc` keeps for itself are of the connection.
                        const isAnswer =
                            error instanceof rpc.ResponseError && !(error.code >= -32099 && error.code <= -32096)
                        if (isAnswer) this.isHung = false
                        done(isAnswer ? error.message : "lost")
                    },
                )
                .finally(() => closed.dispose())
        })
    }

    /** Replaces the client of `connection`, unless that was done already. */
    async restart(connection: rpc.MessageConnection) {
        if (this.connection === connection) {
            const child = this.process
            const exited = new Promise((resolve) => child.once("exit", resolve))
            if (child.exitCode === null && child.signalCode === null) {
                child.kill("SIGKILL")
                await exited
            }
        }
        if (this.isEnding) throw new Error("`teamtypev client` cannot be run")
    }

    private received(method: string, params: any) {
        if (method === "cursor") {
            const tab = [...this.tabs.values()].find((t) => t.uri === params.uri)
            return tab ? tab.onCursor(params) : this.host.cursor(params)
        }
        if (method === "connected") {
            clearTimeout(this.downMessage)
            if (params.why) vscode.window.showWarningMessage(`TeamTypeV: ${params.why}`)
            this.isUp = params.up
            if (params.up) this.host.status(true, this.directory)
            else this.downMessage = setTimeout(() => this.host.status(false, this.directory), DOWN_MESSAGE_MS)
            return
        }
        if (method === "copied") return showCopied(params.file, params.unreadable ? undefined : params.uri)
        const tab = this.tabs.get(params.tab)
        if (!tab) return
        if (method === "opened") {
            tab.isShared = true
            tab.resolveOpened()
        } else if (method === "patch") tab.onPatch(params)
        else if (method === "resend") tab.report(true)
        else if (method === "stopped") this.stop(tab, params.why)
    }

    stop(tab: Tab, why: string) {
        this.close(tab)
        this.host.stopped(tab, why)
    }

    /** `drop`: the plugin writes the file itself, so what has no answer is forgotten. */
    close(tab: Tab, drop = false) {
        if (!this.has(tab)) return
        if (!drop) tab.report()
        this.notify("close", {tab: tab.name, discard: false, drop})
        clearTimeout(tab.holding)
        this.tabs.delete(tab.name)
    }

    /** Lets the client read what was reported, and ends it: its journal has all it was given. */
    async end() {
        this.isEnding = true
        clearTimeout(this.downMessage)
        const child = this.process
        for (const tab of this.tabs.values()) clearTimeout(tab.holding)
        if (child.exitCode !== null || child.signalCode !== null) return
        const exited = new Promise((resolve) => child.once("exit", resolve))
        // Writes go in turn: once this one is through, all before it are. No tab has this name.
        await this.connection.sendNotification("cursor", {tab: "", ranges: []}).catch(() => {})
        child.stdin!.end()
        const timer = setTimeout(() => child.kill("SIGKILL"), END_WAIT_MS)
        await exited
        clearTimeout(timer)
        this.connection.dispose()
    }
}

/** No `uri`: the copy is of what the client had kept, and could not read. */
async function showCopied(file: string, uri?: string) {
    const open = "Open Copy"
    const choice = await vscode.window.showWarningMessage(
        uri === undefined
            ? `TeamTypeV: the client could not read what it had kept of a shared file, which may hold text that was never shared: it is in ${file}.`
            : `TeamTypeV: ${vscode.Uri.parse(uri).fsPath} now shows the shared text. It did not have some text of yours, such as what was typed while TeamTypeV, VS Code or its extensions were restarting or not running, and it cannot be merged safely. Your version is in ${file}: copy what is missing from there.`,
        open,
    )
    if (choice === open) await vscode.window.showTextDocument(vscode.Uri.file(file), {preview: false})
}

/**
 * A change can leave half of a surrogate pair, which is no character: written to the pipe it turns into
 * U+FFFD anyway, and JSON with one is refused. Each counts as one character either way, so positions stay.
 */
function wellFormed(text: string): string {
    return text.replace(/[\ud800-\udbff](?![\udc00-\udfff])|(?<![\ud800-\udbff])[\udc00-\udfff]/g, "\ufffd")
}
