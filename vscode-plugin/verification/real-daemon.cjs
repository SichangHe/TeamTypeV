// SPDX-License-Identifier: AGPL-3.0-or-later
// The REAL functions of src/extension.ts (loadReal) against the REAL daemon: a built `teamtypev`
// (path in TEAMTYPEV_BIN) runs `share` in a temporary directory, and the plugin talks to it through
// `teamtypev client` exactly as in VS Code. Only VS Code itself is replaced: a document with the
// line and character positions of VS Code, and its change events.
//
// Seeded random scenarios on one file: edits of the tab (one change, and events of several changes
// with astral characters and line breaks), a write to the file on disk by someone else, an edit the
// daemon refuses (with the recovery), and the daemon killed (SIGKILL) and started again (with the
// reconnect). Every time things are quiet, the text of the tab, the file on disk, and what a second
// client is told by the daemon (the daemon's own text) must be the same; and every typed character
// is there once, the original ones deleted by somebody not at all.
//
// One gap is known (docs/robustness.md): VS Code does not number its edits, so where the daemon saved
// an edit and was killed before its answer arrived, the plugin reconnects from a text without it and
// sends it again. The judge sees this gap in the reconnect itself (the daemon's text differs from the
// base of `open`), and excuses only what that difference can explain: see `noteGap`. Fixed
// scenarios first show the gap without any timing.
//
// Skips (exit code 0) without TEAMTYPEV_BIN. REAL_SEEDS (default 10), REAL_STEPS (default 20), REAL_FIRST, REAL_VERBOSE.
const assert = require("node:assert/strict")
const fs = require("node:fs")
const net = require("node:net")
const os = require("node:os")
const path = require("node:path")
const {spawn} = require("node:child_process")

const bin = process.env.TEAMTYPEV_BIN
if (!bin) {
    console.log("real-daemon: skipped (TEAMTYPEV_BIN is not set; point it to a built teamtypev to run this)")
    process.exit(0)
}
const {Mutex} = require("async-mutex")
const rpc = require("vscode-jsonrpc/node")
const {loadReal} = require("./real.cjs")

const file = process.env.EXT_FILE || path.join(__dirname, "../src/extension.ts")
const sleep = (ms) => new Promise((resolve) => setTimeout(resolve, ms))

// The programs run with their own home, so that nothing of the machine's settings is read.
// The socket of the daemon lives in the directory: its path has to fit the limit of sockets (104 on macOS).
const shortTmp = fs.existsSync("/tmp") ? "/tmp" : os.tmpdir()
const home = fs.mkdtempSync(path.join(os.tmpdir(), "rdh-"))
for (const key of ["HOME", "XDG_CONFIG_HOME", "XDG_DATA_HOME", "XDG_STATE_HOME", "XDG_CACHE_HOME"]) {
    process.env[key] = path.join(home, key)
    fs.mkdirSync(process.env[key], {recursive: true})
}

// ------------------------------------------------------------------------------------ texts
const cps = (text) => Array.from(text)
const u16 = (text, index) => cps(text).slice(0, index).join("").length
const isOriginal = (c) => c >= "a" && c <= "x"
const BASE = "abcdefgh\nijklmnop\nqrstuvwx\n"
// With CRLF line breaks the file has blank lines: runs of equal breaks are where a diff can put a
// change between the CR and the LF.
const baseOf = (eol) => (eol === "\n" ? BASE : "abcdefgh\n\nijklmnop\n\n\nqrstuvwx\n").replaceAll("\n", eol)
const tabToken = (n) => (n % 2 ? String.fromCodePoint(0x1f300 + n) : String.fromCharCode(0x4e00 + n))
const peerToken = (n) => (n % 2 ? String.fromCodePoint(0x1f600 + n) : String.fromCharCode(0x5e00 + n))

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

/** What the daemon's edit (deltas of positions of the daemon: lines end at LF, characters are code points) makes of `text`. */
function applyDeltas(text, deltas) {
    const chars = cps(text)
    const starts = [0]
    chars.forEach((c, i) => c === "\n" && starts.push(i + 1))
    const at = (p) => {
        assert.ok(p.line < starts.length, "a line of the daemon's text")
        return starts[p.line] + p.character
    }
    const changes = deltas
        .map((d, index) => ({start: at(d.range.start), end: at(d.range.end), text: cps(d.replacement), index}))
        .sort((x, y) => y.start - x.start || y.end - x.end || y.index - x.index)
    for (const c of changes) chars.splice(c.start, c.end - c.start, ...c.text)
    return chars.join("")
}

// ------------------------------------------------------------------------------------ the daemon
const daemons = new Set()

async function startDaemon(dir) {
    const child = spawn(bin, ["--directory", dir, "share", "--no-join-code", "--username", "tester"], {
        stdio: ["ignore", "pipe", "pipe"],
    })
    const log = []
    child.stdout.on("data", (d) => log.push(String(d)))
    child.stderr.on("data", (d) => log.push(String(d)))
    const exited = new Promise((resolve) => child.on("exit", resolve))
    daemons.add(child)
    exited.then(() => daemons.delete(child))
    const socket = path.join(dir, ".teamtypev", "socket")
    const deadline = Date.now() + 30000
    for (;;) {
        if (child.exitCode !== null) throw new Error(`the daemon ended at once:\n${log.join("")}`)
        const up = await new Promise((resolve) => {
            const probe = net.connect(socket)
            probe.on("connect", () => (probe.destroy(), resolve(true)))
            probe.on("error", () => resolve(false))
        })
        if (up && /Sharing/.test(log.join(""))) break
        if (Date.now() > deadline) throw new Error(`the daemon did not start:\n${log.join("")}`)
        await sleep(50)
    }
    return {child, exited, log}
}

async function killDaemon(daemon) {
    daemon.child.kill("SIGKILL")
    await daemon.exited
}

/** The daemon's own text of the file, as a second client is told it when it opens the file. */
async function daemonText(dir, uri) {
    const child = spawn(bin, ["client"], {cwd: dir, stdio: ["pipe", "pipe", "inherit"]})
    const connection = rpc.createMessageConnection(
        new rpc.StreamMessageReader(child.stdout),
        new rpc.StreamMessageWriter(child.stdin),
    )
    const edits = []
    connection.onNotification("edit", (edit) => edits.push(edit))
    connection.onNotification("cursor", () => {})
    connection.listen()
    try {
        await connection.sendRequest("daemonWriter", {})
        await connection.sendRequest(new rpc.RequestType("open"), {uri, content: "", daemonWrites: true})
        await sleep(300)
        let text = ""
        for (const edit of edits) text = applyDeltas(text, edit.delta)
        await connection.sendRequest(new rpc.RequestType("close"), {uri})
        return text
    } finally {
        connection.dispose()
        child.kill()
    }
}

// -------------------------------------------------------------------------- the messages heard
/** How many line breaks a shortest script from `a` to `b` inserts or deletes. */
function changedBreaks(a, b) {
    const x = cps(a)
    const y = cps(b)
    const breaks = (t) => t.filter((c) => c === "\n").length
    let kept = 0
    for (let i = x.length, j = y.length, table = lcsTable(x, y); i > 0 && j > 0; ) {
        if (x[i - 1] === y[j - 1]) {
            if (x[i - 1] === "\n") kept++
            i--
            j--
        } else if (table[i - 1][j] >= table[i][j - 1]) i--
        else j--
    }
    return breaks(x) + breaks(y) - 2 * kept
}
function lcsTable(x, y) {
    const table = [new Array(y.length + 1).fill(0)]
    for (const c of x) {
        const row = table.at(-1)
        const next = [0]
        for (let j = 0; j < y.length; j++) next.push(c === y[j] ? row[j] + 1 : Math.max(next[j], row[j + 1]))
        table.push(next)
    }
    return table
}

/**
 * The plugin's client processes, with their messages heard. For the first `open` of each new process,
 * `onReconnect(base, daemonText)` is told the base sent and the text the daemon had: its answer is
 * the difference, an edit of revision 0. While `ears.deaf`, nothing of the daemon reaches the plugin.
 */
function heardSpawn(ears, onReconnect) {
    let processes = 0
    return (cmd, args, options) => {
        const child = spawn(cmd, args, options)
        const reconnect = ++processes > 1
        let base
        let openId // of the request that sent `base`, until it is answered
        let next = false // the message after that answer is the difference, if there is any
        const messages = (rest, data, take) => {
            rest = Buffer.concat([rest, Buffer.from(data)])
            for (;;) {
                const head = /Content-Length: (\d+)\r\n\r\n/.exec(rest.toString("latin1"))
                if (!head || rest.length < head.index + head[0].length + Number(head[1])) return rest
                const start = head.index + head[0].length
                take(JSON.parse(rest.subarray(start, start + Number(head[1])).toString()))
                rest = rest.subarray(start + Number(head[1]))
            }
        }
        let sent = Buffer.alloc(0)
        const write = child.stdin.write.bind(child.stdin)
        child.stdin.write = (data, ...more) => {
            sent = messages(sent, data, (m) => {
                if (m.method === "open" && reconnect && base === undefined) [base, openId] = [m.params.content, m.id]
            })
            return write(data, ...more)
        }
        let got = Buffer.alloc(0)
        const on = child.stdout.on.bind(child.stdout)
        child.stdout.on = (event, listener) =>
            on(
                event,
                event !== "data"
                    ? listener
                    : (data) => {
                          if (ears.deaf) return
                          got = messages(got, data, (m) => {
                              if (next && m.method === "edit" && m.params.revision === 0)
                                  onReconnect(base, applyDeltas(base, m.params.delta))
                              next = openId !== undefined && m.id === openId
                              if (next) openId = undefined
                          })
                          listener(data)
                      },
            )
        return child
    }
}

// ----------------------------------------------------------------------------------- a scenario
/** Random steps of `seed`, or `fixed(tools)` in a file that starts as `fixedBase`. */
async function scenario(seed, fixed, fixedBase) {
    let s = seed
    const rnd = (n) => {
        s = (s + 0x6d2b79f5) | 0
        let t = Math.imul(s ^ (s >>> 15), 1 | s)
        t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t
        return ((t ^ (t >>> 14)) >>> 0) % n
    }
    const eol = seed % 3 === 2 ? "\r\n" : "\n"
    const ctx = `seed ${seed}${eol === "\n" ? "" : " (CRLF)"}`
    const dir = fs.realpathSync.native(fs.mkdtempSync(path.join(shortTmp, "rd-")))
    fs.mkdirSync(path.join(dir, ".teamtypev"))
    const diskFile = path.join(dir, "note.txt")
    const uri = "file://" + dir + "/note.txt"
    const base = fixedBase ?? baseOf(eol)
    fs.writeFileSync(diskFile, base)

    const world = {
        errors: [],
        typed: new Set(),
        peers: new Set(),
        deleted: new Set(),
        // What the known gap can explain, see `noteGap`.
        twice: new Map(), // typed character: how often the daemon had it unknown to the plugin
        back: new Set(), // deleted original characters the daemon may still have had
        rewritten: new Set(), // original characters of lines the daemon had changed
        breakSlack: 0, // line breaks the text may have too many or too few
        nGaps: 0,
        nTokens: 0,
        breaks: base.split(eol).length - 1, // line breaks the text has to have
        nKills: 0,
        nRefusals: 0,
        nOutside: 0,
    }
    const document = {
        uri: {scheme: "teamtypev", toString: () => "teamtypev:" + uri},
        version: 1,
        text: base,
        getText() {
            return this.text
        },
        get lineCount() {
            return this.text.split(eol).length
        },
        lineAt(n) {
            const lines = this.text.split(eol)
            if (n < 0 || n >= lines.length) throw new Error(`Illegal value for line ${n}`)
            return {text: lines[n]}
        },
        offsetAt(p) {
            return (
                this.text
                    .split(eol)
                    .slice(0, p.line)
                    .reduce((a, l) => a + l.length + eol.length, 0) + p.character
            )
        },
        save: async () => true,
    }
    /**
     * The daemon had `theirs` when the plugin reconnected from `base`: saved edits whose answers never
     * came. The plugin sends their text again (twice), its deletions since `base` meet the daemon's
     * rewritten lines (a deleted original is back), and a line break is as good as any other (a deleted
     * and retyped one cancels in the plugin's difference: lost). The daemon may tell a line it changed
     * as deleted and inserted again; if the plugin moved or deleted something of it, that is twice or
     * back.
     */
    const noteGap = (from, theirs) => {
        if (from === theirs) return
        world.nGaps++
        const lines = new Set(theirs.split("\n"))
        const rewritten = from.split("\n").filter((line) => !lines.has(line)).join("")
        for (const c of [...world.typed, ...world.peers])
            if ((theirs.includes(c) && !from.includes(c)) || rewritten.includes(c))
                world.twice.set(c, (world.twice.get(c) ?? 0) + 1)
        for (const c of rewritten) if (isOriginal(c)) world.rewritten.add(c)
        for (const c of from) if (isOriginal(c) && theirs.includes(c)) world.back.add(c)
        world.breakSlack += changedBreaks(from, theirs)
    }
    const ears = {deaf: false}
    const globals = {
        mutex: new Mutex(),
        deactivating: false,
        pendingRemote: null,
        debug() {},
        rpc,
        fileKey: (u) => u,
        keptBases: {get() {}, update() {}},
        cp: {spawn: heardSpawn(ears, noteGap)},
        resolveLocalCommand: (cmd) => [bin, ...cmd.slice(1)],
        die(text) {
            throw new Error(text)
        },
        showStatus() {},
        disposeStatus() {},
        offerRestart: async () => false, // the scenario starts the daemon itself
        processCursorFromDaemon() {},
        rememberNativeChange() {},
        documentForUri: (u) => (u === uri ? document : undefined),
        protocolUri: () => uri,
        getLines: (d) => d.getText().split(eol),
        setTimeout,
        clearTimeout,
        vscode: {
            workspace: {textDocuments: [document]},
            EventEmitter: class {
                event = () => {}
            },
            Disposable: class {},
            FileSystemError: {Unavailable: (message) => new Error(message)},
            Position,
            Range,
            TextEdit,
            window: {
                showWarningMessage() {},
                showErrorMessage(message) {
                    world.errors.push(String(message))
                },
            },
        },
    }
    const names = [
        "Client", "fromDaemon",
        "Revision",
        "hasTabs",
        "dropClient",
        "nextRetryDelayMs",
        "scheduleRetry",
        "retry",
        "retryNow",
        "reconnect",
        "reconnectTabs",
        "attachSession",
        "editsBetween",
        "changedStretches",
        "MAX_DIFF_COST",
        "MAX_DIFF_WORK",
        "keepLineBreaksWhole",
        "insideLineBreak",
        "insideLineBreakOf",
        "lineBreakSafeEdit",
        "MAX_EDITS",
        "handoffDelta",
        "unlessLost",
        "sendEdit",
        "syncStart",
        "syncLocalEdit",
        "syncAnswered",
        "keepBase",
        "COPY_FIRST",
        "MAX_REJECTED",
        "syncDaemonEdit",
        "startSharedSession",
        "waitForClosedSession",
        "closingKey",
        "closingDocuments",
        "closeType",
        "editType",
        "processEditFromDaemon",
        "processUserEdit",
        "processLocalEdit",
        "processUserClose",
        "clientsForDocument",
        "clientTracksDocument",
        "editsOfChanges",
        "recover",
        "NOT_SHARED",
        "isRefusal",
        "wellFormed",
        "connectionFailed",
        "attachWithoutDaemon",
        "RETRY_FIRST_MS",
        "RETRY_LAST_MS",
        "PROBE_TIMEOUT_MS",
        "vsCodeRangeToTeamtypevRange",
        "vsCodePositionToTeamtypevPosition",
        "UTF16CodeUnitOffsetToCharOffset",
        "teamtypevDeltasToVSCodeTextEdits",
        "teamtypevRangeToVSCodeRange",
        "teamtypevPositionToVSCodePosition",
        "charOffsetToUTF16CodeUnitOffset",
        "contentAfterEdits",
        "deactivate",
        "isHighSurrogate",
        "isLowSurrogate",
    ]
    const {context, fns} = loadReal(names, globals, file)
    context.clients = []

    // The tab: a change fires onDidChangeTextDocument (processUserEdit), with VS Code's positions.
    const positionAt = (offset, text) => {
        const lines = text.slice(0, offset).split(eol)
        return new Position(lines.length - 1, lines.at(-1).length)
    }
    const rangeOf = (a, b, text) => new Range(positionAt(a, text), positionAt(b, text))
    const tabChanges = (changes) => {
        const before = document.text
        const listed = [...changes]
        for (let i = listed.length - 1; i > 0; i--) {
            const j = rnd(i + 1)
            ;[listed[i], listed[j]] = [listed[j], listed[i]]
        }
        // At one offset, the changes take effect in the order listed, insertions before a replacement.
        const order = listed
            .map((change, index) => ({...change, index}))
            .sort((x, y) => x.a - y.a || (x.b > x.a) - (y.b > y.a) || x.index - y.index)
        let after = ""
        let at = 0
        for (const c of order) {
            assert.ok(c.a >= at && c.b >= c.a, "changes of an event must not overlap")
            after += before.slice(at, c.a) + c.text
            at = c.b
        }
        after += before.slice(at)
        document.text = after
        document.version += 1
        fns.processUserEdit({
            document,
            contentChanges: listed.map((c) => ({range: rangeOf(c.a, c.b, before), text: c.text})),
        })
    }
    context.applyEdit = async (doc, edits) => {
        doc.text = fns.contentAfterEdits(doc, edits)
        doc.version += 1
        fns.processUserEdit({document: doc, contentChanges: edits.map((e) => ({range: e.range, text: e.newText}))})
        return true
    }
    const newToken = (make, into) => {
        const token = make(world.nTokens++)
        into.add(token)
        return token
    }
    const place = (text) => {
        // never between the CR and the LF of a line break, where a person cannot be
        const all = cps(text)
        for (;;) {
            const at = rnd(all.length + 1)
            if (!(all[at - 1] === "\r" && all[at] === "\n")) return at
        }
    }
    const breaksIn = (text) => text.split(eol).length - 1

    /** Several changes at once, in units of the text (a character, or a whole line break). */
    const randomChanges = (count) => {
        const text = document.text
        const units = []
        const unitCp = []
        const all = cps(text)
        for (let i = 0; i < all.length; i++) {
            unitCp.push(i)
            if (all[i] === "\r" && all[i + 1] === "\n") (units.push("\r\n"), i++)
            else units.push(all[i])
        }
        unitCp.push(all.length)
        const changes = []
        let cursor = 0
        for (let k = 0; k < count; k++) {
            const last = changes.at(-1)
            let start = Math.min(
                units.length,
                cursor + (rnd(3) === 0 ? 0 : rnd(Math.min(units.length - cursor, 12) + 1)),
            )
            let end = start
            if (last && rnd(4) === 0) start = end = last.s
            else if (rnd(2)) {
                const deletable = (c) => isOriginal(c) || c === eol
                while (end - start < 1 + rnd(3) && end < units.length && deletable(units[end])) end++
            }
            let inserted = ""
            if (end === start || rnd(2)) {
                const token = () => newToken(tabToken, world.typed)
                const forms = [
                    () => token(),
                    () => token() + token(),
                    () => token() + eol,
                    () => eol + token(),
                    () => eol,
                ]
                inserted = forms[rnd(forms.length)]()
            }
            for (let i = start; i < end; i++) {
                if (units[i] === eol) world.breaks--
                else world.deleted.add(units[i])
            }
            world.breaks += breaksIn(inserted)
            changes.push({s: start, e: end, text: inserted})
            cursor = Math.max(cursor, end)
        }
        return changes.map((c) => ({a: u16(text, unitCp[c.s]), b: u16(text, unitCp[c.e]), text: c.text}))
    }

    // ----------------------------------------------------------------- the quiet, and the oracle
    const holders = () => context.clients.filter((c) => uri in c.ot_states)
    const quietNow = () => {
        const [client] = holders()
        if (holders().length !== 1 || context.clients.length !== 1 || client.lost) return false
        const state = client.ot_states[uri]
        return (
            !state.opening &&
            state.sync.unanswered.length === 0 &&
            client.retryTimer === undefined &&
            !client.reconnecting &&
            !globals.mutex.isLocked() &&
            document.text === fs.readFileSync(diskFile, "utf8")
        )
    }
    const describe = () =>
        JSON.stringify({
            tab: document.text,
            disk: fs.existsSync(diskFile) ? fs.readFileSync(diskFile, "utf8") : null,
            clients: context.clients.map((c) => ({
                lost: c.lost,
                tab: uri in c.ot_states,
                state: c.ot_states[uri] && {
                    opening: c.ot_states[uri].opening,
                    unanswered: c.ot_states[uri].sync.unanswered.length,
                },
                timer: c.retryTimer !== undefined,
                reconnecting: !!c.reconnecting,
            })),
            errors: world.errors,
        })
    /** Waits until the tab, the file and the client have settled (they stay so for a moment). */
    const quiet = async (what, ms = 30000) => {
        const deadline = Date.now() + ms
        let good = 0
        while (good < 4) {
            if (world.errors.length) assert.fail(`${ctx} ${what}: error messages: ${describe()}`)
            good = quietNow() ? good + 1 : 0
            if (Date.now() > deadline) assert.fail(`${ctx} ${what}: not quiet after ${ms} ms: ${describe()}`)
            await sleep(60)
        }
    }
    const check = async (what) => {
        await quiet(what)
        const text = document.text
        const where = `${ctx} ${what}`
        assert.deepEqual(world.errors, [], where + ": no message was shown")
        assert.equal(await daemonText(dir, uri), text, where + ": the daemon's text is the tab's")
        assert.equal(fs.readFileSync(diskFile, "utf8"), text, where + ": the file is the tab's")
        const count = (c) => cps(text).filter((x) => x === c).length
        for (const c of [...world.typed, ...world.peers]) {
            assert.ok(
                count(c) >= 1 && count(c) <= 1 + (world.twice.get(c) ?? 0),
                `${where}: ${c.codePointAt(0).toString(16)} is there ${count(c)} times in ${JSON.stringify(text)}`,
            )
        }
        for (const c of base)
            if (isOriginal(c))
                assert.ok(
                    world.deleted.has(c)
                        ? count(c) === 0 || (world.back.has(c) && count(c) === 1)
                        : count(c) === 1 || (world.rewritten.has(c) && count(c) === 2),
                    `${where}: original ${c} ${count(c)} times in ${JSON.stringify(text)}`,
                )
        const breaks = breaksIn(text)
        assert.ok(
            Math.abs(breaks - world.breaks) <= world.breakSlack,
            `${where}: ${breaks} line breaks, expected ${world.breaks}: ${JSON.stringify(text)}`,
        )
        if (eol === "\r\n")
            assert.ok(!/\r(?!\n)|(?<!\r)\n/.test(text), `${where}: only whole CRLF breaks: ${JSON.stringify(text)}`)
    }

    // ------------------------------------------------------------------------------ the steps
    const steps = {
        edit() {
            const at = u16(document.text, place(document.text))
            const token = newToken(tabToken, world.typed)
            tabChanges([{a: at, b: at, text: token}])
        },
        event() {
            tabChanges(randomChanges(2 + rnd(4)))
        },
        async outside() {
            // Somebody else writes the file: from the text it has now, not from an older one.
            await quiet("before an outside write")
            const old = fs.readFileSync(diskFile, "utf8")
            const all = cps(old)
            let next
            let deletedBreak = false
            const originals = all.map((c, i) => (isOriginal(c) ? i : -1)).filter((i) => i >= 0)
            const breakAt = [...old.matchAll(/\r\n/g)].map((m) => m.index)
            if (eol === "\r\n" && breakAt.length && rnd(2) === 0) {
                // A whole line break goes: the daemon's diff of this can start between its CR and its LF.
                const i = breakAt[rnd(breakAt.length)]
                world.breaks--
                deletedBreak = true
                next = old.slice(0, i) + old.slice(i + 2)
            } else if (originals.length && rnd(3) === 0) {
                const i = originals[rnd(originals.length)]
                world.deleted.add(all[i])
                next = all
                    .slice(0, i)
                    .concat(all.slice(i + 1))
                    .join("")
            } else {
                const at = place(old)
                const token = newToken(peerToken, world.peers)
                const form = [token, token + eol, eol + token][rnd(3)]
                world.breaks += breaksIn(form)
                next = all.slice(0, at).join("") + form + all.slice(at).join("")
            }
            fs.writeFileSync(diskFile, next)
            world.nOutside++
            // A line break deleted twice (here and in the tab) is deleted once: let the tab take it first.
            if (deletedBreak) await quiet("after an outside write that deleted a line break")
        },
        refuse() {
            // An edit the daemon cannot accept (two operations): it answers an error and forgets the
            // file for this editor, and the plugin shares the tab again.
            const [client] = holders()
            const state = client?.ot_states[uri]
            if (!client || client.lost || !state || state.opening) return
            const at = {line: 0, character: 0}
            const edit = {
                uri,
                revision: state.revision.daemon,
                delta: [
                    {range: {start: at, end: at}, replacement: "?"},
                    {range: {start: at, end: at}, replacement: "?"},
                ],
            }
            fns.sendEdit(client, state, edit, document.text).catch(() => {})
            world.nRefusals++
        },
        async kill() {
            // The daemon dies; the tab goes on being typed on; the daemon starts again.
            const inFlight = rnd(2) === 0
            if (!inFlight) await quiet("before killing the daemon")
            await killDaemon(daemon)
            world.nKills++
            for (let k = rnd(3); k > 0; k--) steps[rnd(2) ? "edit" : "event"]()
            await sleep(rnd(3) * 400)
            daemon = await startDaemon(dir)
            fns.retryNow(dir).catch(() => {})
        },
    }

    let daemon = await startDaemon(dir)
    const client = new fns.Client("teamtypev", ["teamtypev", "client"], dir)
    context.clients = [client]
    await fns.startSharedSession(client, uri, base, base, async () => {})
    await check("after opening")
    if (fixed) {
        await fixed({
            document,
            world,
            tabChanges,
            /** The daemon saves what `typed` does, is killed before the plugin hears of it, and `after` is typed. */
            async unanswered(typed, after) {
                ears.deaf = true
                typed()
                const deadline = Date.now() + 10000
                while (fs.readFileSync(diskFile, "utf8") !== document.text) {
                    assert.ok(Date.now() < deadline, `${ctx}: the daemon did not save`)
                    await sleep(20)
                }
                await killDaemon(daemon)
                ears.deaf = false
                after()
                daemon = await startDaemon(dir)
                await fns.retryNow(dir)
                await quiet("after the gap")
                assert.equal(await daemonText(dir, uri), document.text, `${ctx}: the daemon's text is the tab's`)
                assert.equal(world.nGaps, 1, `${ctx}: the judge sees the gap`)
                return document.text
            },
        })
    }
    const stepCount = Number(process.env.REAL_STEPS ?? 20)
    for (let step = 0; !fixed && step < stepCount; step++) {
        const roll = rnd(20)
        if (roll < 6) steps.edit()
        else if (roll < 11) steps.event()
        else if (roll < 13) await sleep(rnd(200))
        else if (roll < 15) await steps.outside()
        else if (roll < 17) steps.refuse()
        else if (roll < 18 && world.nKills < 2) await steps.kill()
        else if (roll < 19) await check(`step ${step}`)
        else await sleep(30)
        assert.deepEqual(world.errors, [], `${ctx} step ${step} (${roll}): no message was shown`)
    }
    if (!fixed) await check("at the end")
    fns.deactivate()
    await killDaemon(daemon)
    fs.rmSync(dir, {recursive: true, force: true})
    return world
}

// A write to the pipe of a process that has just died fails inside vscode-jsonrpc with a rejection
// nobody can catch (VS Code logs it). Any other unhandled rejection is a failure.
let lateWriteErrors = 0
process.on("unhandledRejection", (error) => {
    if (error && (error.code === "EPIPE" || error.code === "ERR_STREAM_DESTROYED")) lateWriteErrors++
    else throw error
})

/**
 * The known gap, without timing: what the daemon saved and never answered. Each asserts the wrong text
 * of today. Once VS Code numbers its edits, they fail: then assert the right text.
 */
async function knownGap() {
    const insert = (tools, a, text) => tools.tabChanges([{a, b: a, text}])
    const remove = (tools, a, b) => tools.tabChanges([{a, b, text: ""}])
    // Typed once, there twice.
    await scenario(
        0,
        async (tools) => {
            const text = await tools.unanswered(
                () => insert(tools, 2, "X"),
                () => {},
            )
            assert.equal(text, "abXXcde\n", "known gap: typed text")
        },
        "abcde\n",
    )
    // A line break deleted, saved, and typed again: the plugin's difference has no change, so it is lost.
    await scenario(
        0,
        async (tools) => {
            const text = await tools.unanswered(
                () => remove(tools, 3, 4),
                () => insert(tools, 3, "\n"),
            )
            assert.equal(text, "ab\ncd\n", "known gap: a retyped line break")
        },
        "ab\n\ncd\n",
    )
    // A line cut in two, saved; then a character of it deleted. The daemon tells the cut line as one
    // line deleted and two new ones, so the plugin's deletion meets the old line only.
    await scenario(
        0,
        async (tools) => {
            const text = await tools.unanswered(
                () =>
                    tools.tabChanges([
                        {a: 3, b: 4, text: "\nQRSTUV"},
                        {a: 8, b: 8, text: "WXYZ"},
                    ]),
                () => remove(tools, 0, 1),
            )
            assert.equal(text, "ijk\nQRSTUVmnopWXYZ\n\nQRSTUVWXYZ", "known gap: a deleted character")
        },
        "ijklmnop\n",
    )
}

async function main() {
    const n = Number(process.env.REAL_SEEDS ?? 10)
    const totals = {kills: 0, refusals: 0, outside: 0, gaps: 0}
    try {
        await knownGap()
        for (let seed = Number(process.env.REAL_FIRST ?? 1); seed <= n; seed++) {
            if (process.env.REAL_VERBOSE) console.log(`seed ${seed}`)
            const world = await scenario(seed)
            totals.kills += world.nKills
            totals.refusals += world.nRefusals
            totals.outside += world.nOutside
            totals.gaps += world.nGaps
        }
    } finally {
        for (const child of daemons) child.kill("SIGKILL")
        fs.rmSync(home, {recursive: true, force: true})
    }
    console.log(
        `real-daemon: ok (${n} scenarios against ${path.basename(bin)}: ${totals.kills} kills, ${totals.refusals} refused edits, ${totals.outside} outside writes, ${totals.gaps} reconnects with the known gap, ${lateWriteErrors} writes to a dead pipe)`,
    )
    process.exit(0)
}
main().catch((error) => {
    console.error(error)
    for (const child of daemons) child.kill("SIGKILL")
    process.exit(1)
})
