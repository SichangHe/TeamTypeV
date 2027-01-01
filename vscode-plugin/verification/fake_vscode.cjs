// SPDX-FileCopyrightText: 2026 Sichang He
//
// SPDX-License-Identifier: AGPL-3.0-or-later

// What the plugin uses of VS Code, for the tests: the built plugin (out/) is loaded against it and
// talks to a real `teamtypev`. `Renderer` is what outlives the extension host: the documents and
// their unsaved texts, the tabs, and the workspace state. `Host` is 1 extension host.
const cp = require("node:child_process")
const fs = require("node:fs")
const path = require("node:path")
const url = require("node:url")
const Module = require("node:module")

class Position {
    constructor(line, character) {
        Object.assign(this, {line, character})
    }
}
class Range {
    constructor(a, b, c, d) {
        this.start = c === undefined ? a : new Position(a, b)
        this.end = c === undefined ? b : new Position(c, d)
    }
}
class Selection extends Range {
    constructor(anchor, active) {
        super(anchor, active)
        Object.assign(this, {anchor, active})
    }
}
class TextEdit {
    constructor(range, newText) {
        Object.assign(this, {range, newText})
    }
    static replace(range, text) {
        return new TextEdit(range, text)
    }
}
class WorkspaceEdit {
    edits = []
    set(uri, edits) {
        this.edits.push({uri, edits})
    }
    replace(uri, range, text) {
        this.set(uri, [new TextEdit(range, text)])
    }
    insert(uri, at, text) {
        this.replace(uri, new Range(at, at), text)
    }
}
class Uri {
    constructor(scheme, fsPath) {
        Object.assign(this, {scheme, fsPath})
    }
    static file(file) {
        return new Uri("file", file)
    }
    static parse(text) {
        const scheme = text.slice(0, text.indexOf(":"))
        return new Uri(scheme, url.fileURLToPath("file" + text.slice(scheme.length)))
    }
    static joinPath(base, ...parts) {
        return new Uri(base.scheme, path.join(base.fsPath, ...parts))
    }
    with({scheme}) {
        return new Uri(scheme, this.fsPath)
    }
    toString() {
        return this.scheme + url.pathToFileURL(this.fsPath).href.slice("file".length)
    }
}
class TabInputText {
    constructor(uri) {
        this.uri = uri
    }
}
class FileSystemError extends Error {
    static Unavailable = (message) => new FileSystemError(message)
    static FileNotFound = (message) => new FileSystemError(String(message))
    static NoPermissions = () => new FileSystemError("no permissions")
}

/** 1 open document, with VS Code's lines: CR LF, CR or LF end them. */
class Document {
    version = 1
    isDirty = false
    constructor(renderer, uri, text) {
        Object.assign(this, {renderer, uri, text})
    }
    get fileName() {
        return this.uri.fsPath
    }
    get eol() {
        return this.text.includes("\r\n") ? 2 : 1
    }
    getText() {
        return this.text
    }
    starts() {
        return [0, ...[...this.text.matchAll(/\r\n|\r|\n/g)].map((m) => m.index + m[0].length)]
    }
    get lineCount() {
        return this.starts().length
    }
    lineAt(line) {
        const starts = this.starts()
        if (line >= starts.length) throw new Error(`no line ${line}`)
        return {text: this.text.slice(starts[line], starts[line + 1]).replace(/[\r\n]+$/, "")}
    }
    offsetAt({line, character}) {
        const starts = this.starts()
        return Math.min(starts[Math.min(line, starts.length - 1)] + character, this.text.length)
    }
    positionAt(offset) {
        const starts = this.starts()
        let line = starts.length - 1
        while (starts[line] > offset) line--
        return new Position(line, offset - starts[line])
    }
    /** As 1 change event of VS Code. `edits` do not overlap. */
    edit(edits) {
        const changes = edits
            .map((e) => ({start: this.offsetAt(e.range.start), end: this.offsetAt(e.range.end), text: e.newText}))
            .sort((a, b) => b.start - a.start || b.end - a.end)
        let text = this.text
        for (const c of changes) text = text.slice(0, c.start) + c.text + text.slice(c.end)
        if (text === this.text) return
        this.text = text
        this.version += 1
        this.isDirty = true
        const contentChanges = changes.map((c) => ({rangeOffset: c.start, rangeLength: c.end - c.start, text: c.text}))
        this.renderer.host?.fire("change", {document: this, contentChanges})
    }
    async save() {
        const host = this.renderer.host
        host.fire("willSave", {document: this})
        await host.participants()
        const version = this.version
        try {
            await host.provider.writeFile(this.uri)
        } catch (error) {
            host.errors.push(error.message)
            return false
        }
        if (this.version === version) this.isDirty = false
        return true
    }
    type(at, text, deleted = 0) {
        const range = new Range(this.positionAt(at), this.positionAt(at + deleted))
        this.edit([new TextEdit(range, text)])
    }
}

class Renderer {
    documents = []
    state = new Map()
    host
    memento = {
        get: (key, or) => (this.state.has(key) ? structuredClone(this.state.get(key)) : or),
        update: async (key, value) => void this.state.set(key, structuredClone(value)),
    }
}

/** 1 extension host, with its own copy of the plugin. */
class Host {
    listeners = {}
    errors = []
    warnings = []
    infos = []
    status = []
    /** A save waits for this, as for a formatter. */
    participants = async () => {}
    /** What happens while VS Code is about to close tabs. */
    beforeClose = async () => {}
    /** Before an edit of the plugin is applied: what is typed meanwhile makes it refused. */
    beforeApply = async () => {}

    constructor(renderer, directory, command) {
        this.renderer = renderer
        renderer.host = this
        const config = {teamtypev: {cmd: command, rootMarkers: [".teamtypev"]}}
        const on = (name) => (listener) => {
            ;(this.listeners[name] ??= []).push(listener)
            return {dispose() {}}
        }
        const message = (list) => async (text) => void list.push(text)
        const host = this
        const vscode = {
            Position,
            Range,
            Selection,
            TextEdit,
            WorkspaceEdit,
            Uri,
            TabInputText,
            FileSystemError,
            EndOfLine: {LF: 1, CRLF: 2},
            StatusBarAlignment: {Left: 1},
            DecorationRangeBehavior: {ClosedClosed: 1},
            ThemeColor: class {},
            Disposable: class {},
            EventEmitter: class {
                event = () => ({dispose() {}})
            },
            commands: {
                registerCommand: (name, run) => ((host.commands ??= {})[name] = run),
                executeCommand: async (name) => {
                    // A command takes a round trip to the window.
                    await new Promise((resolve) => setTimeout(resolve, 20))
                    if (name === "workbench.action.revertAndCloseActiveEditor") host.close(host.activeDocument)
                },
            },
            workspace: {
                get textDocuments() {
                    return renderer.documents
                },
                getConfiguration: () => ({get: (key, or) => (key === "configs" ? config : or)}),
                registerFileSystemProvider: (_, provider) => (host.provider = provider),
                openTextDocument: (uri) => host.open(uri),
                applyEdit: async ({edits}) => {
                    // As VS Code, which refuses an edit that changes nothing.
                    if (edits.every((edit) => edit.edits.length === 0)) return false
                    const versions = edits.map(({uri}) => host.find(uri).version)
                    await host.beforeApply()
                    await new Promise((resolve) => setImmediate(resolve))
                    if (renderer.host !== host) return false
                    if (edits.some(({uri}, i) => host.find(uri).version !== versions[i])) return false
                    for (const {uri, edits: list} of edits) host.find(uri).edit(list)
                    await host.afterApply?.()
                    if (renderer.host !== host) return false
                    return true
                },
                onDidChangeTextDocument: on("change"),
                onDidOpenTextDocument: on("open"),
                onDidCloseTextDocument: on("close"),
                onWillSaveTextDocument: on("willSave"),
                onWillRenameFiles: on("willRename"),
                onDidRenameFiles: on("didRename"),
            },
            window: {
                showErrorMessage: message(host.errors),
                showWarningMessage: message(host.warnings),
                showInformationMessage: message(host.infos),
                showTextDocument: async (target) => {
                    const document = target instanceof Uri ? await host.open(target) : target
                    host.activeDocument = document
                    return (vscode.window.activeTextEditor = {document, selections: [], revealRange() {}})
                },
                createStatusBarItem: () => ({
                    set text(text) {
                        host.status.push(text)
                    },
                    show() {},
                    dispose() {},
                }),
                createTextEditorDecorationType: () => ({}),
                // Where VS Code would draw others' cursors, as offsets when they were placed.
                get visibleTextEditors() {
                    return renderer.documents.map((d) => ({
                        document: d,
                        setDecorations: (_, options) => {
                            d.cursors = options.map((o) => d.offsetAt(o.range.start))
                        },
                    }))
                },
                onDidChangeTextEditorSelection: on("selection"),
                onDidChangeActiveTextEditor: on("active"),
                tabGroups: {
                    get all() {
                        const tabs = renderer.documents.map((d) => ({
                            isDirty: d.isDirty,
                            input: new TabInputText(d.uri),
                            document: d,
                        }))
                        return [{tabs}]
                    },
                    close: async (tabs) => {
                        await host.beforeClose()
                        // VS Code asks about unsaved text, and here the person cancels.
                        if ([tabs].flat().some((tab) => tab.document.isDirty)) return false
                        for (const tab of [tabs].flat()) host.close(tab.document)
                        return true
                    },
                },
            },
        }
        const out = path.join(__dirname, "..", "out")
        for (const file of Object.keys(require.cache)) if (file.startsWith(out)) delete require.cache[file]
        const load = Module._load
        // A killed host starts no client anew: its plugin gets a program that ends at once.
        const spawn = (program, args, options) =>
            host.isKilled ? cp.spawn("true", [], options) : cp.spawn(program, args, options)
        const stubs = {vscode, child_process: {...cp, spawn}}
        Module._load = (request, ...rest) => stubs[request] ?? load(request, ...rest)
        try {
            this.plugin = require(path.join(out, "extension.js"))
        } finally {
            Module._load = load
        }
        this.vscode = vscode
        this.directory = directory
        this.plugin.activate({subscriptions: [], workspaceState: renderer.memento})
    }

    fire(name, event) {
        for (const listener of this.listeners[name] ?? []) listener(event)
    }

    find(uri) {
        return this.renderer.documents.find((d) => d.uri.toString() === uri.toString())
    }

    async open(uri) {
        const found = this.find(uri)
        if (found) return found
        const bytes = uri.scheme === "file" ? fs.readFileSync(uri.fsPath) : this.provider.readFile(uri)
        const text = new TextDecoder("utf-8").decode(bytes)
        const document = new Document(this.renderer, uri, text)
        this.renderer.documents.push(document)
        this.fire("open", document)
        return document
    }

    close(document) {
        const index = this.renderer.documents.indexOf(document)
        if (index < 0) return
        this.renderer.documents.splice(index, 1)
        document.isClosed = true
        this.fire("close", document)
    }

    /** "Don't Save": VS Code reads the document again and marks it clean. It closes it only minutes later. */
    discard(document) {
        const length = document.text.length
        const text = new TextDecoder().decode(this.provider.readFile(document.uri))
        const contentChanges = text === document.text ? [] : [{rangeOffset: 0, rangeLength: length, text}]
        document.version += contentChanges.length
        Object.assign(document, {text, isDirty: false})
        this.fire("change", {document, contentChanges})
    }

    /** Another language mode: VS Code closes the document and opens one anew, unsaved text and all. */
    changeLanguage(document) {
        this.close(document)
        const next = new Document(this.renderer, document.uri, document.text)
        next.isDirty = document.isDirty
        this.renderer.documents.push(next)
        this.fire("open", next)
        return next
    }

    /** What a person does to open a file: the shared tab of it, once the plugin made one. */
    async share(file) {
        await this.open(Uri.file(file))
        const shared = () => this.renderer.documents.find((d) => d.uri.scheme === "teamtypev" && d.fileName === file)
        for (let i = 0; i < 200 && !shared(); i++) await new Promise((resolve) => setTimeout(resolve, 50))
        if (!shared()) throw new Error(`no shared tab of ${file}: ${[...this.errors, ...this.warnings]}`)
        // Its native tab is closed by the plugin, which the fake leaves to here.
        this.renderer.documents = this.renderer.documents.filter((d) => d.uri.scheme !== "file" || d.fileName !== file)
        await new Promise((resolve) => setTimeout(resolve, 100))
        return shared()
    }

    /** The host ends, as at a reload (`orderly`) or when it is killed. Documents stay. */
    async stop(orderly = true) {
        this.renderer.host = undefined
        if (orderly) await this.plugin.deactivate()
        else {
            this.isKilled = true
            for (const pid of clientsOf(process.pid, this.directory)) process.kill(pid, "SIGKILL")
        }
    }
}

/** The `teamtypev client` processes that `parent` started in `directory`. */
function clientsOf(parent, directory) {
    return fs
        .readdirSync("/proc")
        .filter((pid) => {
            try {
                const stat = fs.readFileSync(`/proc/${pid}/stat`, "utf8")
                const ppid = Number(stat.slice(stat.lastIndexOf(")") + 2).split(" ")[1])
                const command = fs.readFileSync(`/proc/${pid}/cmdline`, "utf8").split("\0")
                return (
                    ppid === parent && command.includes("client") && fs.readlinkSync(`/proc/${pid}/cwd`) === directory
                )
            } catch {
                return false
            }
        })
        .map(Number)
}

module.exports = {Document, Host, Renderer, Uri, Position, Range, Selection, TextEdit, clientsOf}
