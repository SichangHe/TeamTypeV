// SPDX-License-Identifier: AGPL-3.0-or-later
// Reconnect of shared tabs after the daemon was down, run against the REAL functions and the real
// `Client` class of src/extension.ts (EXT_FILE overrides the file, to replay a test against a
// mutated or older version).
//
// Parts: the acked-text state machine and the edit splitter alone; deterministic cases; then
// seeded random scenarios. A scenario has a tab (the plugin) and a simulated daemon that mirrors
// the Rust one: OTServer of crates/teamtype/src/ot.rs (queue of unconfirmed operations, transform,
// revisions), `open` of editor_connection.rs/daemon.rs (OT server starts from the editor's
// `content`; the daemon answers with the diff from `content` to its own text, an edit at editor
// revision 0, after the response), exact_diff of types.rs, one response per request before the
// notifications it causes, and editor edits with more than one operation refused. Messages are
// delivered one at a time in random order; the daemon dies at a random point (messages in flight
// are lost, its text stays, as it persists an edit before answering it) and starts again later;
// both sides change while apart; a retry timer fires at random times.
// Oracle after settling: no error message and no refused request; the tab and the daemon have the
// same text; every typed character (unique ones) is there exactly once, a deleted original one
// not at all. The one allowed exception is the documented gap: a character typed in an edit the
// daemon applied but died before answering is there exactly twice.
const assert = require("node:assert/strict")
const path = require("node:path")
const {EventEmitter} = require("node:events")
const {Mutex} = require("async-mutex")
const {loadReal} = require("./real.cjs")

const file = process.env.EXT_FILE ?? path.join(__dirname, "../src/extension.ts")
const uri = "file:///note.txt"
const directory = "/d"
const flush = async () => {
    for (let i = 0; i < 8; i++) await new Promise((r) => setImmediate(r))
}

// ---------------------------------------------------------------- state machine and splitter alone
{
    const {fns} = loadReal(
        ["syncStart", "syncLocalEdit", "syncAnswered", "syncDaemonEdit", "nextRetryDelayMs", "RETRY_FIRST_MS", "RETRY_LAST_MS"],
        {},
        file,
    )
    const s = fns.syncStart("A")
    assert.equal(s.acked, "A")
    assert.equal(fns.syncLocalEdit(s, "AB"), 1)
    assert.equal(fns.syncLocalEdit(s, "ABC"), 2)
    assert.equal(s.acked, "A", "an edit alone proves nothing")
    fns.syncAnswered(s, 1)
    assert.equal(s.acked, "AB")
    assert.equal(s.unanswered.length, 1)
    fns.syncAnswered(s, 2)
    assert.equal(s.acked, "ABC")
    assert.equal(fns.syncLocalEdit(s, "ABCD"), 3)
    assert.equal(fns.syncLocalEdit(s, "ABCDE"), 4)
    fns.syncDaemonEdit(s, "xABCDE")
    assert.deepEqual([s.acked, s.unanswered.length], ["xABCDE", 0])
    fns.syncAnswered(s, 3) // the answer came after the accepted daemon edit: it says nothing new
    assert.equal(s.acked, "xABCDE")
    assert.equal(fns.syncLocalEdit(s, "xABCDEF"), 5)
    fns.syncAnswered(s, 5)
    assert.equal(s.acked, "xABCDEF")
    assert.equal(fns.syncStart("").acked, "")

    const delays = []
    for (let d; delays.length < 9; ) delays.push((d = fns.nextRetryDelayMs(d)))
    assert.deepEqual(delays, [1000, 2000, 4000, 8000, 16000, 30000, 30000, 30000, 30000])
}

// The edits of `editsBetween` applied one after another turn `before` into `after`, each leaves the
// text it says, and there is one per changed stretch (last first), so text between stretches is kept.
{
    const {fns} = loadReal(["editsBetween", "handoffDelta", "changedStretches", "MAX_DIFF_COST", "MAX_DIFF_WORK", "MAX_EDITS"], {}, file)
    const offset = (chars, p) => {
        const lines = chars.join("").split("\n")
        assert.ok(p.line < lines.length && p.character <= [...lines[p.line]].length)
        return [...lines.slice(0, p.line).join("\n")].length + (p.line ? 1 : 0) + p.character
    }
    const apply = (text, delta) => {
        const chars = [...text]
        const [d] = delta
        const [s, e] = [offset(chars, d.range.start), offset(chars, d.range.end)]
        assert.ok(s <= e)
        return chars.slice(0, s).join("") + d.replacement + chars.slice(e).join("")
    }
    let seed = 7
    const rnd = (n) => ((seed = (seed * 1103515245 + 12345) & 0x7fffffff), seed % n)
    const atoms = ["a", "b", "c", "\n", "🥕", "é", "字", " "]
    const gen = (max) => Array.from({length: rnd(max)}, () => atoms[rnd(atoms.length)]).join("")
    for (let i = 0; i < 4000; i++) {
        const before = gen(14)
        const after = rnd(3) ? gen(14) : before + gen(3) // sometimes only an append
        const edits = fns.editsBetween(before, after)
        let text = before
        for (const edit of edits) {
            assert.equal(edit.delta.length, 1)
            text = apply(text, edit.delta)
            assert.equal(text, edit.text, `snapshot of ${JSON.stringify([before, after])}`)
        }
        assert.equal(text, after, JSON.stringify([before, after]))
        assert.equal(edits.length === 0, before === after)
    }
    // Two separate changes are two edits; the unchanged text between them is not touched.
    const edits = fns.editsBetween("one\ntwo\nthree\n", "ONE\ntwo\nthrEE\n")
    assert.equal(edits.length, 2)
    assert.deepEqual(Array.from(edits, (e) => e.delta[0].range.start.line), [2, 0])
    // Longer texts with a few changes: still one edit each (the work is that of the changes, not of the length).
    for (let i = 0; i < 300; i++) {
        const before = Array.from({length: 150 + rnd(300)}, () => "abc\n"[rnd(4)]).join("")
        const chars = [...before]
        for (let k = rnd(6); k > 0; k--) chars.splice(rnd(chars.length), rnd(3), ...Array.from({length: rnd(3)}, () => "xyz"[rnd(3)]))
        const after = chars.join("")
        let text = before
        for (const edit of fns.editsBetween(before, after)) {
            text = apply(text, edit.delta)
            assert.equal(text, edit.text)
        }
        assert.equal(text, after)
    }
    {
        const lines = Array.from({length: 30000}, (_, i) => "line number " + i + " of the file")
        const edited = (k) => lines.map((l, i) => (i % Math.floor(lines.length / k) === 5 ? l + " changed" : l)).join("\n")
        const before = lines.join("\n")
        let t = Date.now()
        const few = fns.editsBetween(before, edited(8))
        assert.equal(few.length, 8, "a large file with a few scattered changes: one edit per change")
        let text = before
        for (const edit of few) text = apply(text, edit.delta)
        assert.equal(text, edited(8))
        // Many scattered changes: a single edit for the span, fast, with no table of the size of the texts.
        const many = fns.editsBetween(before, edited(500))
        assert.equal(many.length, 1)
        assert.equal(apply(before, many[0].delta), edited(500))
        assert.ok(Date.now() - t < 5000, "large texts are diffed in bounded time")
    }
    // Too many stretches, or too many changed characters: one edit for the whole span.
    const many = Array.from({length: 60}, (_, i) => "line" + i + "\n").join("")
    assert.equal(fns.editsBetween(many, many.replaceAll("line", "LINE")).length, 1)
    assert.equal(fns.editsBetween("a".repeat(2500) + "m" + "a".repeat(2500), "b".repeat(2500) + "m" + "b".repeat(2500)).length, 1)
}

// ------------------------------------------------------------------------ simulated daemon (Rust)
const baseLen = (op) => op.reduce((n, c) => n + (c.r ?? c.d ?? 0), 0)
const retainTo = (op, len) => (len > baseLen(op) ? [...op, {r: len - baseLen(op)}] : op)
const unitLen = (c) => (c.i !== undefined ? [...c.i].length : (c.r ?? c.d))

/** `OTServer::force_apply`: an operation shorter than the text retains the rest. */
function forceApply(text, op) {
    const padded = retainTo(op, text.length)
    if (baseLen(padded) !== text.length) throw new Error(`cannot apply ${JSON.stringify(op)} to ${JSON.stringify(text)}`)
    let out = ""
    let at = 0
    for (const c of padded) {
        if (c.r !== undefined) out += text.slice(at, (at += c.r))
        else if (c.d !== undefined) at += c.d
        else out += c.i
    }
    return out
}

/** `OperationSeq::transform`: both operations have the same base length; `a`'s insertions go first. */
function transform(a, b) {
    const xs = a.map((c) => ({...c}))
    const ys = b.map((c) => ({...c}))
    const [a1, b1] = [[], []]
    let [i, j] = [0, 0]
    while (i < xs.length || j < ys.length) {
        const [x, y] = [xs[i], ys[j]]
        if (x?.i !== undefined) {
            a1.push({i: x.i})
            b1.push({r: unitLen(x)})
            i++
        } else if (y?.i !== undefined) {
            a1.push({r: unitLen(y)})
            b1.push({i: y.i})
            j++
        } else {
            if (!x || !y) throw new Error("transform: lengths differ")
            const n = Math.min(unitLen(x), unitLen(y))
            if (x.r !== undefined && y.r !== undefined) (a1.push({r: n}), b1.push({r: n}))
            else if (x.d !== undefined && y.r !== undefined) a1.push({d: n})
            else if (x.r !== undefined && y.d !== undefined) b1.push({d: n})
            for (const c of [x, y]) c[c.r !== undefined ? "r" : "d"] -= n
            if (x.r === 0 || x.d === 0) i++
            if (y.r === 0 || y.d === 0) j++
        }
    }
    return [a1, b1]
}

function positionOf(offset, text) {
    const lines = text.slice(0, offset).split("\n")
    return {line: lines.length - 1, character: lines.at(-1).length}
}
function offsetOf(p, text) {
    const lines = text.split("\n")
    if (p.line >= lines.length || p.character > lines[p.line].length) throw new Error("position outside the text")
    return lines.slice(0, p.line).reduce((n, l) => n + l.length + 1, 0) + p.character
}

/** `EditorTextDelta::try_from_delta`: positions are those of `content`, before the operation. */
function opToDelta(op, content) {
    const delta = []
    let at = 0
    for (const c of op) {
        if (c.r !== undefined) at += c.r
        else if (c.d !== undefined) {
            delta.push({range: {start: positionOf(at, content), end: positionOf(at + c.d, content)}, replacement: ""})
            at += c.d
        } else delta.push({range: {start: positionOf(at, content), end: positionOf(at, content)}, replacement: c.i})
    }
    return delta
}

/** `TextDelta::try_from_ed_delta`: a single operation only. */
function deltaToOp(delta, content) {
    if (delta.length > 1) throw new Error("We don't yet support EditorTextDelta with multiple operations.")
    const [d] = delta
    if (!d) return []
    const [s, e] = [offsetOf(d.range.start, content), offsetOf(d.range.end, content)]
    if (e < s) throw new Error("range ends before it starts")
    const op = [{r: s}]
    if (e > s) op.push({d: e - s})
    if (d.replacement) op.push({i: d.replacement})
    return op
}

/** `exact_diff` of types.rs for texts of distinct characters: same prefix/suffix cut, table and tie-break. */
function diffOp(a, b) {
    if (a === b) return null
    let start = 0
    while (start < a.length && start < b.length && a[start] === b[start]) start++
    let end = 0
    while (end < a.length - start && end < b.length - start && a.at(-1 - end) === b.at(-1 - end)) end++
    const [x, y] = [a.slice(start, a.length - end), b.slice(start, b.length - end)]
    const width = y.length + 1
    const table = new Array((x.length + 1) * width).fill(0)
    for (let i = x.length - 1; i >= 0; i--)
        for (let j = y.length - 1; j >= 0; j--)
            table[i * width + j] =
                x[i] === y[j]
                    ? table[(i + 1) * width + j + 1] + 1
                    : Math.max(table[(i + 1) * width + j], table[i * width + j + 1])
    const op = start ? [{r: start}] : []
    const push = (kind, text) => {
        const last = op.at(-1)
        if (kind === "r" && last?.r !== undefined) last.r += text.length
        else if (kind === "d" && last?.d !== undefined) last.d += text.length
        else if (kind === "i" && last?.i !== undefined) last.i += text
        else op.push(kind === "r" ? {r: text.length} : kind === "d" ? {d: text.length} : {i: text})
    }
    let [i, j] = [0, 0]
    while (i < x.length || j < y.length) {
        if (i < x.length && j < y.length && x[i] === y[j]) (push("r", x[i]), i++, j++)
        else if (i < x.length && (j === y.length || table[(i + 1) * width + j] >= table[i * width + j + 1]))
            (push("d", x[i]), i++)
        else (push("i", y[j]), j++)
    }
    if (end) op.push({r: end})
    return op
}

/** `OTServer` of ot.rs for one file of one editor. */
class OT {
    constructor(initial) {
        this.editorRev = 0
        this.daemonRev = 0
        this.queue = []
        this.current = initial
        this.confirmed = initial
    }
    applyCrdtChange(op) {
        if (baseLen(op) > this.current.length) throw new Error("CRDT change does not fit the current content")
        const delta = opToDelta(op, this.current)
        this.queue.push(op)
        this.daemonRev++
        this.current = forceApply(this.current, op)
        return {revision: this.editorRev, delta}
    }
    applyEditorOperation({revision, delta}) {
        this.editorRev++
        if (revision > this.daemonRev) throw new Error("Editor has seen a daemon revision from the future.")
        const toTransform = this.daemonRev - revision
        if (this.queue.length < toTransform) throw new Error("We don't have enough operations cached.")
        for (const op of this.queue.splice(0, this.queue.length - toTransform))
            this.confirmed = forceApply(this.confirmed, op)
        let op = deltaToOp(delta, this.confirmed)
        this.confirmed = forceApply(this.confirmed, op)
        const queue = []
        for (const mine of this.queue) {
            const len = Math.max(baseLen(mine), baseLen(op))
            const [minePrime, theirPrime] = transform(retainTo(mine, len), retainTo(op, len))
            queue.push(minePrime)
            op = theirPrime
        }
        this.queue = queue
        this.current = forceApply(this.current, op)
        let text = this.confirmed
        const toEditor = this.queue.map((queued) => {
            const message = {revision: this.editorRev, delta: opToDelta(queued, text)}
            text = forceApply(text, queued)
            return message
        })
        return [op, toEditor]
    }
}

// --------------------------------------------------------------------------------- the world
const BASE = "abcdefgh\nijklmnop\nqrstuvwx\n"
const isOriginal = (c) => c >= "a" && c <= "x"
const tabToken = (n) => String.fromCharCode(0x4e00 + n)
const peerToken = (n) => String.fromCharCode(0x5e00 + n)

class Position {
    constructor(line, character) {
        this.line = line
        this.character = character
    }
}
class Range {
    constructor(start, end) {
        this.start = start
        this.end = end
    }
}
class TextEdit {
    constructor(range, newText) {
        this.range = range
        this.newText = newText
    }
    static replace(range, newText) {
        return new TextEdit(range, newText)
    }
}

class FakeProcess extends EventEmitter {
    constructor() {
        super()
        this.exitCode = null
        this.signalCode = null
        this.dead = false
        this.stdout = {process: this}
        this.stdin = {}
    }
    kill() {
        this.dead = true
    }
}

/** What `vscode-jsonrpc`'s connection does for the plugin: requests that never settle once closed. */
class Connection {
    constructor(world, process) {
        this.world = world
        this.process = process
        this.closed = false
        this.toDaemon = []
        this.toEditor = []
        this.pending = new Map()
        this.handlers = {}
        this.ot = new Map() // uri -> OT, the daemon side
        this.sent = new Map() // uri -> text typed in each edit sent, by number
        this.processed = new Map() // uri -> edits the daemon processed
        this.learned = new Map() // uri -> edits the editor knows the daemon processed
        this.nextId = 1
    }
    listen() {}
    onNotification(name, handler) {
        this.handlers[name] = handler
    }
    sendNotification() {}
    dispose() {
        this.closed = true
        for (const {reject} of this.pending.values()) reject(new Error("Pending response rejected since connection got disposed"))
        this.pending.clear()
    }
    sendRequest(type, params) {
        if (this.closed) throw new Error("Connection is closed")
        const method = typeof type === "string" ? type : type.method
        const id = this.nextId++
        const request = {id, method, params: JSON.parse(JSON.stringify(params))}
        if (method === "open") this.sent.set(params.uri, [])
        if (method === "edit") {
            const sent = this.sent.get(params.uri)
            sent.push(params.delta.map((d) => d.replacement).join(""))
            request.n = sent.length
        }
        this.toDaemon.push(request)
        return new Promise((resolve, reject) => this.pending.set(id, {resolve, reject, request}))
    }
    get live() {
        return !this.closed && !this.process.dead && this.world.up
    }
}

function makeWorld(seed, {interleave = true} = {}) {
    let s = seed
    const rnd = (n) => {
        s = (s + 0x6d2b79f5) | 0
        let t = Math.imul(s ^ (s >>> 15), 1 | s)
        t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t
        return ((t ^ (t >>> 14)) >>> 0) % n
    }
    const world = {
        rnd,
        up: true,
        text: BASE, // the daemon's text (CRDT document)
        conns: [],
        timers: new Map(),
        errors: [],
        violations: [],
        delays: [],
        typed: new Set(), // characters typed on the tab
        peers: new Set(), // characters typed on the daemon side
        deleted: new Set(), // original characters deleted by anyone
        doubled: new Set(), // typed characters allowed twice: in an edit the daemon applied, never answered
        nTokens: 0,
        nDeaths: 0,
        inflight: 0,
        nOffers: 0, // times the person was told that TeamTypeV does not run
        nNotRunning: 0, // times the status bar said so
        restartChosen: false,
        hang: false, // the daemon accepts connections and never answers
    }
    const document = {
        uri: {scheme: "teamtypev"},
        version: 1,
        text: BASE,
        getText() {
            return this.text
        },
        get lineCount() {
            return this.text.split("\n").length
        },
        lineAt(n) {
            const lines = this.text.split("\n")
            if (n < 0 || n >= lines.length) throw new Error(`Illegal value for line ${n}`)
            return {text: lines[n]}
        },
        offsetAt(p) {
            return this.text.split("\n").slice(0, p.line).reduce((a, l) => a + l.length + 1, 0) + p.character
        },
        save: async () => true,
    }
    const rpc = {
        StreamMessageReader: class {
            constructor(stream) {
                this.stream = stream
            }
        },
        StreamMessageWriter: class {},
        RequestType: class {
            constructor(method) {
                this.method = method
            }
        },
        NotificationType: class {
            constructor(method) {
                this.method = method
            }
        },
        createMessageConnection(reader) {
            const connection = new Connection(world, reader.stream.process)
            world.conns.push(connection)
            return connection
        },
    }
    const cp = {
        spawn() {
            const process = new FakeProcess()
            // `teamtypev client` exits at once when no daemon listens.
            if (!world.up) {
                process.dead = true
                setImmediate(() => process.emit("exit"))
            }
            return process
        },
    }
    let nextTimer = 1
    const globals = {
        mutex: new Mutex(),
        deactivating: false,
        pendingRemote: null,
        debug() {},
        rpc,
        cp,
        resolveLocalCommand: (cmd) => cmd,
        die(text) {
            throw new Error(text)
        },
        showStatus(connected) {
            if (!connected) world.nNotRunning++
        },
        disposeStatus() {},
        offerRestart: async () => {
            world.nOffers++
            world.restartChosen = rnd(2) === 0
            return world.restartChosen
        },
        processCursorFromDaemon() {},
        rememberNativeChange() {},
        documentForUri: (u) => (u === uri ? document : undefined),
        protocolUri: () => uri,
        getLines: (d) => d.getText().split("\n"),
        setTimeout(fn, ms) {
            const id = nextTimer++
            world.timers.set(id, {fn, ms})
            world.delays.push(ms)
            return id
        },
        clearTimeout(id) {
            world.timers.delete(id)
        },
        vscode: {
            Position,
            Range,
            TextEdit,
            window: {
                showErrorMessage(message) {
                    world.errors.push(String(message))
                },
            },
        },
    }
    const names = [
        "Client", "Revision", "hasTabs", "dropClient", "RETRY_FIRST_MS", "RETRY_LAST_MS", "PROBE_TIMEOUT_MS", "nextRetryDelayMs",
        "scheduleRetry", "retry", "retryNow", "reconnect", "reconnectTabs", "attachSession", "editsBetween",
        "changedStretches", "MAX_DIFF_COST", "MAX_DIFF_WORK", "MAX_EDITS", "handoffDelta", "unlessLost", "sendEdit", "syncStart", "syncLocalEdit",
        "syncAnswered", "syncDaemonEdit", "startSharedSession", "waitForClosedSession", "closingKey",
        "closingDocuments", "closeType", "editType", "processEditFromDaemon", "processUserEdit", "processLocalEdit",
        "processUserClose", "clientsForDocument", "clientTracksDocument", "vsCodeChangeEventToTeamtypevEdits",
        "vsCodeChangeToTeamtypevDelta", "vsCodeRangeToTeamtypevRange", "vsCodePositionToTeamtypevPosition",
        "UTF16CodeUnitOffsetToCharOffset", "teamtypevDeltasToVSCodeTextEdits", "teamtypevRangeToVSCodeRange",
        "teamtypevPositionToVSCodePosition", "charOffsetToUTF16CodeUnitOffset", "contentAfterEdits", "deactivate", "isHighSurrogate", "isLowSurrogate",
    ]
    const {context, fns} = loadReal(names, globals, file)
    context.clients = []
    world.context = context
    world.fns = fns
    world.document = document

    // The tab: an edit changes the text and fires onDidChangeTextDocument (processUserEdit).
    const rangeOf = (a, b) => {
        const [p, q] = [positionOf(a, document.text), positionOf(b, document.text)]
        return new Range(new Position(p.line, p.character), new Position(q.line, q.character))
    }
    world.tabChange = (a, b, text) => {
        const range = rangeOf(a, b)
        document.text = document.text.slice(0, a) + text + document.text.slice(b)
        document.version += 1
        fns.processUserEdit({document, contentChanges: [{range, text}]})
    }
    world.newToken = (make, into) => {
        const token = make(world.nTokens++)
        into.add(token)
        return token
    }
    let landOnEnd = false
    // How a daemon edit reaches the tab: as one change event of its own, or after a keystroke at the end.
    context.applyEdit = async (_client, doc, edit) => {
        if (landOnEnd) world.tabChange(doc.text.length, doc.text.length, world.newToken(tabToken, world.typed))
        const edits = fns.teamtypevDeltasToVSCodeTextEdits(doc, edit.delta)
        const content = fns.contentAfterEdits(doc, edits)
        doc.text = content
        doc.version += 1
        fns.processUserEdit({document: doc, contentChanges: edits.map((e) => ({range: e.range, text: e.newText}))})
        return true
    }
    world.deliverTo = {
        daemon: (connection) => daemonHandle(world, connection, connection.toDaemon.shift()),
        editor: async (connection) => {
            landOnEnd = interleave && rnd(4) === 0
            const message = connection.toEditor.shift()
            if (message.response) {
                const {resolve, reject, request} = connection.pending.get(message.id)
                connection.pending.delete(message.id)
                if (message.error) reject(new Error(message.error))
                else {
                    if (request.method === "edit") learn(connection, request.params.uri, request.n)
                    resolve("success")
                }
            } else {
                const {uri: u, revision} = message.params
                const accepted = revision === (connection.sent.get(u)?.length ?? 0)
                const sent = connection.sent.get(u)?.length ?? 0
                await connection.handlers.edit(message.params)
                if (accepted) learn(connection, u, sent)
            }
            await flush()
        },
    }
    world.liveConnections = () => world.conns.filter((c) => c.live)
    world.deliverable = () => {
        const out = []
        for (const c of world.liveConnections()) {
            if (c.toDaemon.length) out.push(["daemon", c])
            if (c.toEditor.length) out.push(["editor", c])
        }
        return out
    }
    world.deliverSome = async () => {
        const choices = world.deliverable()
        if (!choices.length) return false
        const [to, connection] = choices[rnd(choices.length)]
        await world.deliverTo[to](connection)
        return true
    }
    world.deliverAll = async () => {
        while (await world.deliverSome());
        await flush()
    }
    world.fireTimer = async () => {
        const ids = [...world.timers.keys()]
        if (!ids.length) return false
        const id = ids[rnd(ids.length)]
        const {fn} = world.timers.get(id)
        world.timers.delete(id)
        world.run(fn())
        await flush()
        return true
    }
    /** An attempt to reconnect waits for the daemon's answers, which the scenario delivers meanwhile. */
    world.run = (promise) => {
        world.inflight++
        Promise.resolve(promise).then(
            () => world.inflight--,
            (error) => (world.inflight--, world.violations.push(`attempt threw: ${error}`)),
        )
    }
    world.retryNow = async () => {
        world.run(fns.retryNow(directory))
        await flush()
    }
    /** The daemon changes its text (a peer, or the disk while it was down) and tells the editors. */
    world.peerChange = (op) => {
        world.text = forceApply(world.text, op)
        for (const c of world.liveConnections()) {
            const ot = c.ot.get(uri)
            if (!ot) continue
            c.toEditor.push({notification: true, params: {uri, ...ot.applyCrdtChange(op)}})
            if (ot.current !== world.text) world.violations.push("daemon text and its OT server text differ")
        }
    }
    /** Ground truth of the gap: typed characters of edits the daemon processed that nothing told the editor. */
    world.gap = () => {
        const gap = new Set()
        for (const c of world.liveConnections()) {
            for (const [u, sent] of c.sent) {
                for (let n = (c.learned.get(u) ?? 0) + 1; n <= (c.processed.get(u) ?? 0); n++)
                    for (const ch of sent[n - 1]) if (world.typed.has(ch)) gap.add(ch)
            }
        }
        return gap
    }
    world.die = () => {
        world.nDeaths++
        for (const ch of world.gap()) world.doubled.add(ch)
        const live = world.liveConnections()
        world.up = false
        for (const c of live) {
            c.closed = true
            c.toDaemon = []
            c.toEditor = []
            c.process.dead = true
            c.process.emit("exit")
        }
    }
    world.start = () => {
        world.up = true
    }
    world.tabText = () => document.text
    world.rnd = rnd
    return world
}

function learn(connection, u, n) {
    connection.learned.set(u, Math.max(connection.learned.get(u) ?? 0, n))
}

function daemonHandle(world, connection, request) {
    const respond = (error) => connection.toEditor.push({response: true, id: request.id, error})
    const notify = (messages) => messages.forEach((m) => connection.toEditor.push({notification: true, params: {uri, ...m}}))
    const {method, params} = request
    try {
        if (method === "daemonWriter") {
            if (!world.hang) respond()
        }
        else if (method === "open") {
            const ot = new OT(params.content)
            connection.ot.set(params.uri, ot)
            connection.processed.set(params.uri, 0)
            const op = diffOp(params.content, world.text)
            respond()
            if (op) notify([ot.applyCrdtChange(op)])
            if (ot.current !== world.text) world.violations.push("open: OT text differs from the daemon text")
        } else if (method === "edit") {
            const ot = connection.ot.get(params.uri)
            if (!ot) throw new Error("File not found")
            const [op, toEditor] = ot.applyEditorOperation(params)
            connection.processed.set(params.uri, ot.editorRev)
            world.text = forceApply(world.text, op)
            if (ot.current !== world.text) world.violations.push("edit: OT text differs from the daemon text")
            respond()
            notify(toEditor)
        } else if (method === "close") {
            connection.ot.delete(params.uri)
            respond()
        } else throw new Error(`unexpected request ${method}`)
    } catch (error) {
        world.violations.push(`${method}: ${error.message}`)
        respond(error.message)
    }
}

/** Opens the tab as `openSharedDocument` does, then lets the daemon answer. */
async function openTab(world) {
    const {context, fns, document} = world
    const client = new fns.Client("teamtypev", ["teamtypev", "client"], directory)
    context.clients = [client]
    const started = fns.startSharedSession(client, uri, document.getText().split("\n"), BASE, BASE, async () => {})
    await flush()
    await world.deliverAll()
    await started
    return client
}

const tabClients = (world) => world.context.clients.filter((c) => uri in c.ot_states)

// ---------------------------------------------------------------------------------- the oracle
function check(world, ctx) {
    assert.deepEqual(world.violations, [], ctx + " refused or inconsistent requests")
    assert.deepEqual(world.errors, [], ctx + " error messages")
    // Only a death of the daemon is told; a failed attempt to reconnect is silent.
    assert.ok(world.nOffers <= world.nDeaths && world.nNotRunning <= world.nDeaths, ctx + " told too often")
    const text = world.tabText()
    assert.equal(text, world.text, ctx + " tab and daemon text")
    const count = (c) => [...text].filter((x) => x === c).length
    for (const c of [...world.typed, ...world.peers]) {
        const expected = world.doubled.has(c) ? 2 : 1
        assert.equal(count(c), expected, `${ctx} typed ${c.codePointAt(0).toString(16)} in ${JSON.stringify(text)}`)
    }
    for (const c of BASE) if (isOriginal(c)) assert.equal(count(c), world.deleted.has(c) ? 0 : 1, `${ctx} original ${c}`)
    assert.equal(count("\n"), 3, ctx + " line breaks")
    const holders = tabClients(world)
    assert.equal(holders.length, 1, ctx + " one client holds the tab")
    assert.equal(holders[0].lost, false, ctx + " the client is connected")
    assert.equal(world.context.clients.length, 1, ctx + " no other client is kept")
    assert.equal(world.timers.size, 0, ctx + " no retry timer is left")
    for (const ms of world.delays) assert.ok([1000, 2000, 4000, 8000, 16000, 30000, 10000].includes(ms), ctx + " delay " + ms)
}

/** The daemon runs again; timers fire and messages flow until the tab is connected and quiet. */
async function settle(world, ctx) {
    world.start()
    for (let round = 0; round < 80; round++) {
        await world.deliverAll()
        const lost = world.context.clients.some((c) => c.lost)
        const busy = world.inflight || world.context.clients.some((c) => c.reconnecting)
        if (!lost && !busy && !world.deliverable().length) return
        if (busy) continue
        assert.ok(world.timers.size, ctx + " a lost client with tabs must have a retry scheduled")
        await world.fireTimer()
    }
    assert.fail(ctx + " did not settle")
}

// ------------------------------------------------------------------------ deterministic cases
const tabEdit = (world, at, text, del = 0) => world.tabChange(at, at + del, text)

async function cases() {
    // Typed while the daemon was down, a peer change while it was down, and an edit both have.
    {
        const w = makeWorld(1)
        const client = await openTab(w)
        tabEdit(w, 0, "T1") // answered
        await w.deliverAll()
        w.die()
        tabEdit(w, 2, "T2") // typed while lost: must not throw, nothing is sent
        assert.ok(client.lost)
        w.peerChange(
            [{r: 5}, {i: "P1"}], // the daemon side changes its text while it is down
        )
        await settle(w, "typed while down")
        check(w, "typed while down")
        assert.ok(w.tabText().includes("T1") && w.tabText().includes("T2") && w.tabText().includes("P1"))
    }
    // Edits sent but not processed by the daemon (in flight when it died) are shared once.
    {
        const w = makeWorld(2)
        await openTab(w)
        w.typed.add(tabToken(900))
        tabEdit(w, 3, tabToken(900))
        const connection = w.conns[0]
        assert.equal(connection.toDaemon.length, 1)
        w.die() // the edit never reached the daemon
        await settle(w, "unprocessed edit")
        check(w, "unprocessed edit")
    }
    // The documented gap: processed, answer lost. The text is there twice, and only that.
    {
        const w = makeWorld(3)
        await openTab(w)
        const token = tabToken(901)
        w.typed.add(token)
        tabEdit(w, 3, token)
        await w.deliverTo.daemon(w.conns[0]) // the daemon applies it and queues the answer
        w.die()
        assert.ok(w.doubled.has(token))
        await settle(w, "answer lost")
        check(w, "answer lost")
        assert.equal([...w.tabText()].filter((c) => c === token).length, 2)
    }
    // An answered edit is not repeated, even though both sides have it and the tab typed more since.
    {
        const w = makeWorld(4)
        await openTab(w)
        const [a, b] = [tabToken(902), tabToken(903)]
        w.typed.add(a)
        w.typed.add(b)
        tabEdit(w, 3, a)
        await w.deliverAll()
        tabEdit(w, 5, b)
        w.die()
        await settle(w, "answered")
        check(w, "answered")
    }
    // A peer's edit the tab accepted counts as known: not repeated at reconnect.
    {
        const w = makeWorld(5)
        await openTab(w)
        w.peers.add(peerToken(1))
        w.peerChange([{r: 4}, {i: peerToken(1)}])
        await w.deliverAll()
        assert.ok(w.tabText().includes(peerToken(1)))
        w.die()
        await settle(w, "accepted peer edit")
        check(w, "accepted peer edit")
    }
    // Failed attempts are silent and back off; closing the tab stops them and drops the client.
    {
        const w = makeWorld(6)
        const client = await openTab(w)
        w.die()
        assert.ok(client.lost && w.timers.size === 1)
        for (let i = 0; i < 5; i++) {
            await w.fireTimer()
            assert.equal(w.timers.size, 1, "a failed attempt schedules the next one")
        }
        assert.deepEqual(w.errors, [])
        assert.deepEqual(w.delays.filter((ms) => ms !== 10000), [1000, 2000, 4000, 8000, 16000, 30000])
        assert.equal(w.context.clients.length, 1, "failed probes are not kept")
        w.fns.processUserClose(w.document)
        assert.equal(w.timers.size, 0, "closing the last tab stops the retries")
        assert.equal(w.context.clients.length, 0)
    }
    // The new client is lost while its attempt waits for the mutex: the tab stays with the lost
    // client, which retries; nothing is stranded on the dead one.
    {
        const w = makeWorld(9)
        await openTab(w)
        w.die()
        w.start()
        const release = await w.context.mutex.acquire()
        await w.retryNow()
        await w.deliverAll() // the new client's daemonWriter is answered
        w.die()
        release()
        await flush()
        assert.equal(tabClients(w).length, 1)
        assert.ok(tabClients(w)[0].lost)
        await settle(w, "lost while waiting")
        check(w, "lost while waiting")
    }
    // The daemon dies before it answers `open` of the first session: the opening settles anyway.
    {
        const w = makeWorld(10)
        const client = new w.fns.Client("teamtypev", ["teamtypev", "client"], directory)
        w.context.clients = [client]
        const started = w.fns.startSharedSession(client, uri, w.document.getText().split("\n"), BASE, BASE, async () => {})
        await flush()
        w.die()
        const settled = await Promise.race([started.then(() => "settled"), flush().then(() => "hung")])
        assert.equal(settled, "settled", "the opening must not hang for a lost client")
        await settle(w, "lost during open")
        check(w, "lost during open")
    }
    // Deactivating stops the retries; a timer that fires anyway does nothing.
    {
        const w = makeWorld(7)
        const client = await openTab(w)
        w.die()
        const [{fn}] = w.timers.values()
        w.fns.deactivate()
        assert.equal(w.timers.size, 0)
        w.start()
        await fn()
        await flush()
        assert.equal(w.conns.length, 1, "no new connection after deactivating")
        assert.ok(client.lost)
    }
    // Starting TeamTypeV from the offer retries at once; the daemon not up yet changes nothing.
    {
        const w = makeWorld(8)
        await openTab(w)
        w.die()
        await w.retryNow()
        assert.equal(w.timers.size, 1)
        w.start()
        await w.retryNow()
        await w.deliverAll()
        check(w, "retry now")
    }
    // A daemon that accepts the connection and never answers: the attempt fails by itself, the
    // process is killed, nobody is told, and the next attempt is scheduled.
    {
        const w = makeWorld(14)
        const client = await openTab(w)
        w.die()
        w.start()
        w.hang = true
        await w.fireTimer() // the retry: a probe is started
        const probe = client.probe
        assert.ok(probe && !probe.process.dead, "a probe waits for the daemon")
        const [[id, timeout]] = [...w.timers].filter(([, t]) => t.ms === 10000)
        w.timers.delete(id)
        w.run(timeout.fn())
        await flush()
        assert.ok(probe.process.dead, "the probe is killed")
        assert.equal(client.probe, undefined)
        assert.deepEqual(w.errors, [])
        assert.equal(w.timers.size, 1, "the next attempt is scheduled")
        assert.ok(client.lost && w.context.clients.length === 1)
        w.hang = false
        await settle(w, "hung probe")
        check(w, "hung probe")
    }
    // Deactivating kills a probe that waits for an answer.
    {
        const w = makeWorld(15)
        const client = await openTab(w)
        w.die()
        w.start()
        w.hang = true
        await w.fireTimer()
        const probe = client.probe
        assert.ok(probe && !probe.process.dead)
        w.fns.deactivate()
        assert.ok(probe.process.dead, "the probe is killed on deactivate")
        await flush()
        assert.equal(w.timers.size, 0, "its timeout is cleared")
        assert.deepEqual(w.errors, [])
        assert.equal(w.inflight, 0)
    }
}

// ------------------------------------------------------------------------------ random scenarios
async function scenario(seed) {
    const w = makeWorld(seed)
    const {rnd} = w
    await openTab(w)
    const ctx = `seed ${seed}`
    const originalAt = (text) => {
        const at = [...text].map((c, i) => (isOriginal(c) ? i : -1)).filter((i) => i >= 0)
        return at.length ? at[rnd(at.length)] : -1
    }
    for (let step = 0; step < 70; step++) {
        const kind = rnd(14)
        const where = `${ctx} step ${step} kind ${kind}`
        if (kind <= 2) {
            const at = rnd(w.tabText().length + 1)
            tabEdit(w, at, w.newToken(tabToken, w.typed))
        } else if (kind === 3) {
            const at = originalAt(w.tabText())
            if (at >= 0) {
                const c = w.tabText()[at]
                w.deleted.add(c)
                tabEdit(w, at, rnd(2) ? "" : w.newToken(tabToken, w.typed), 1)
            }
        } else if (kind <= 7) await w.deliverSome()
        else if (kind === 8) {
            if (rnd(2)) {
                const at = rnd(w.text.length + 1)
                w.peerChange([{r: at}, {i: w.newToken(peerToken, w.peers)}])
            } else {
                const at = originalAt(w.text)
                if (at >= 0) {
                    w.deleted.add(w.text[at])
                    w.peerChange([{r: at}, {d: 1}])
                }
            }
        } else if (kind === 9) {
            if (w.up && w.nDeaths < 3 && rnd(2)) {
                // The gap repeats characters; a second one on top would repeat repeated characters,
                // which the diff of equal characters cannot tell apart. One gap per scenario.
                if (w.doubled.size && w.gap().size) await w.deliverAll()
                w.die()
            }
        } else if (kind === 10) {
            if (!w.up) w.start()
        } else if (kind === 11) await w.fireTimer()
        else if (kind === 12) await w.retryNow()
        else await w.deliverSome()
        await flush()
        assert.deepEqual(w.errors, [], where + " error messages")
        assert.deepEqual(w.violations, [], where + " refused requests")
    }
    await settle(w, ctx)
    check(w, ctx)
    return {deaths: w.nDeaths, gaps: w.doubled.size ? 1 : 0}
}

async function main() {
    await cases()
    let [deaths, gaps] = [0, 0]
    const n = Number(process.env.SEEDS ?? 600)
    for (let seed = 1; seed <= n; seed++) {
        const result = await scenario(seed)
        deaths += result.deaths
        gaps += result.gaps
    }
    assert.ok(deaths > n / 3, "the scenarios must kill the daemon often enough")
    assert.ok(gaps > n / 50, "the scenarios must reach the documented gap sometimes")
    console.log(`reconnect: ok (${n} random scenarios, ${deaths} daemon deaths, ${gaps} with the documented gap)`)
}
main().catch((e) => {
    console.error(e)
    process.exitCode = 1
})
