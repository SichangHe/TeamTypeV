// SPDX-License-Identifier: AGPL-3.0-or-later
// Regression tests of the editor side of the protocol, run against the REAL functions of
// src/extension.ts (EXT_FILE overrides the file, to replay a test against an older version).
// Rule: a daemon message with revision == editor_rev must end in exactly one of
//   apply / no-op (daemon += 1)  or  reject (empty delta with revision = daemon, editor += 1);
// a message with another revision is ignored.
const assert = require("node:assert/strict")
const path = require("node:path")
const {Mutex} = require("async-mutex")
const {loadReal} = require("./real.cjs")

const file = process.env.EXT_FILE ?? path.join(__dirname, "../src/extension.ts")
const uri = "file:///note.txt"

function setup({applyEdit, convert = () => [], content = () => "new", withDocument = true, daemon = 0, editor = 0}) {
    const sent = [], errors = []
    const document = {version: 1, text: "base", getText() { return this.text }, save: async () => true}
    const client = {
        name: "c", directory: "/d",
        ot_states: {[uri]: {revision: {daemon, editor}, content: ["base"], text: "base"}},
        connection: {sendRequest: (type, edit) => { sent.push(edit); return Promise.resolve() }},
    }
    const {context, fns} = loadReal(["processEditFromDaemon", "wellFormed", "sendEdit", "syncStart", "syncLocalEdit", "syncAnswered", "keepBase", "MAX_REJECTED", "syncDaemonEdit"], {
        mutex: new Mutex(), pendingRemote: null, editType: "edit", debug() {}, keptBases: {get() {}, update() {}},
        documentForUri: () => (withDocument ? document : undefined),
        teamtypevDeltasToVSCodeTextEdits: convert, contentAfterEdits: content,
        applyEdit: applyEdit ?? (async () => true),
        processLocalEdit() {}, 
        vscode: {window: {showErrorMessage(m) { errors.push(String(m)) }}},
    }, file)
    client.ot_states[uri].sync = fns.syncStart("base")
    return {client, sent, errors, run: edit => fns.processEditFromDaemon(client, edit)}
}
const rev = c => [c.ot_states[uri].revision.daemon, c.ot_states[uri].revision.editor]
const empties = sent => sent.filter(e => e.delta.length === 0).map(e => [e.revision])

async function main() {
    // ignore-stale: no state change, nothing sent
    for (const r of [0, 2]) {
        const t = setup({editor: 1, daemon: 1})
        await t.run({uri, revision: r, delta: []})
        assert.deepEqual(rev(t.client), [1, 1]); assert.equal(t.sent.length, 0)
    }
    // unchanged content counts as applied
    {
        const t = setup({content: () => "base"})
        await t.run({uri, revision: 0, delta: []})
        assert.deepEqual(rev(t.client), [1, 0]); assert.equal(t.sent.length, 0)
    }
    // reject: position conversion throws (daemon edit does not fit the buffer)
    {
        const t = setup({convert: () => { throw new Error("Could not convert char offset") }, daemon: 3, editor: 3})
        await t.run({uri, revision: 3, delta: [{}]})
        assert.deepEqual(rev(t.client), [3, 4]); assert.deepEqual(empties(t.sent), [[3]])
        assert.equal(t.errors.length, 1)
    }
    // reject: workspace.applyEdit throws
    {
        const t = setup({applyEdit: async () => { throw new Error("boom") }})
        await t.run({uri, revision: 0, delta: [{}]})
        assert.deepEqual(rev(t.client), [0, 1]); assert.deepEqual(empties(t.sent), [[0]])
    }
    // reject: applyEdit returns false (existing behaviour)
    {
        const t = setup({applyEdit: async () => false})
        await t.run({uri, revision: 0, delta: [{}]})
        assert.deepEqual(rev(t.client), [0, 1]); assert.deepEqual(empties(t.sent), [[0]])
    }
    // reject: state exists but no document
    {
        const t = setup({withDocument: false})
        await t.run({uri, revision: 0, delta: [{}]})
        assert.deepEqual(rev(t.client), [0, 1]); assert.deepEqual(empties(t.sent), [[0]])
    }
    // closed uri: no state, ignored without effect
    {
        const t = setup({})
        delete t.client.ot_states[uri]
        await t.run({uri, revision: 0, delta: [{}]})
        assert.equal(t.sent.length, 0)
    }

    // contentAfterEdits: two insertions at one point keep their order (VS Code applies them in order)
    {
        const {fns} = loadReal(["contentAfterEdits"], {})
        const d = {getText: () => "0123456789", offsetAt: p => p.o}
        const ed = (s, e, t) => ({range: {start: {o: s}, end: {o: e}}, newText: t})
        assert.equal(fns.contentAfterEdits(d, [ed(5, 5, "A"), ed(5, 5, "B")]), "01234AB56789")
        assert.equal(fns.contentAfterEdits(d, [ed(5, 5, "A"), ed(5, 6, "")]), "01234A6789")
        assert.equal(fns.contentAfterEdits(d, [ed(2, 3, "X"), ed(7, 7, "Y")]), "01X3456Y789")
    }

    // handoffDelta: applying the delta to `before` (daemon positions: LF-only lines, char columns) gives `after`
    {
        const {fns} = loadReal(["handoffDelta", "insideLineBreak"], {})
        const atoms = ["a", "b", "\n", "\r\n", "\r", "🥕", " ", "é", "字", "\u0085"]
        let seed = 12345
        const rnd = n => { seed = (seed * 1103515245 + 12345) & 0x7fffffff; return seed % n }
        const gen = () => Array.from({length: rnd(7)}, () => atoms[rnd(atoms.length)]).join("")
        const off = (text, p) => {
            const lines = text.split("\n")
            assert.ok(p.line < lines.length)
            const chars = [...lines[p.line]]
            assert.ok(p.character <= chars.length)
            return [...lines.slice(0, p.line).join("\n")].length + (p.line ? 1 : 0) + p.character
        }
        for (let i = 0; i < 20000; i++) {
            const before = gen(), after = gen()
            const delta = fns.handoffDelta(before, after)
            if (!delta.length) { assert.equal(before, after); continue }
            assert.equal(delta.length, 1)
            const b = [...before]
            const s = off(before, delta[0].range.start), e = off(before, delta[0].range.end)
            assert.ok(s <= e)
            assert.equal(b.slice(0, s).join("") + delta[0].replacement + b.slice(e).join(""), after)
        }
    }

    // close then reopen: an old-session message with revision == new editor revision must not be applied
    {
        const sent = []
        let answerClose
        const closeAnswer = new Promise(r => { answerClose = r })
        const client = {
            name: "c", directory: "/d", lostCallbacks: new Set(), ot_states: {[uri]: {revision: {daemon: 0, editor: 0}, content: []}},
            connection: {sendRequest: (type, p) => (type === "close" ? closeAnswer : Promise.resolve(sent.push(p)))},
        }
        const mutex = new Mutex()
        const document = {uri: {scheme: "teamtypev"}, version: 1, getText: () => "base", save: async () => true}
        const {fns} = loadReal(["processEditFromDaemon", "processUserClose", "waitForClosedSession", "closingKey", "closingDocuments", "unlessLost", "sendEdit", "syncStart", "syncLocalEdit", "syncAnswered", "keepBase", "MAX_REJECTED", "syncDaemonEdit"], {
            mutex, pendingRemote: null, editType: "edit", closeType: "close", debug() {}, keptBases: {get() {}, update() {}},
            documentForUri: () => document, protocolUri: () => uri, clientsForDocument: () => [client],
            teamtypevDeltasToVSCodeTextEdits: () => [], contentAfterEdits: () => "OLD-SESSION-EDIT",
            applyEdit: async () => { client.applied = (client.applied ?? 0) + 1; return false },
            processLocalEdit() {}, vscode: {window: {showErrorMessage() {}}},
        }, file)
        client.ot_states[uri].sync = fns.syncStart("base")
        const release = await mutex.acquire() // the mutex is busy, so the old message queues
        const old = fns.processEditFromDaemon(client, {uri, revision: 0, delta: [{}]})
        fns.processUserClose(document)
        assert.equal(client.ot_states[uri], undefined)
        let reopened = false
        const reopen = fns.waitForClosedSession(client, uri).then(() => {
            client.ot_states[uri] = {revision: {daemon: 0, editor: 0}, content: []} // what openSharedDocument does next
            reopened = true
        })
        await new Promise(r => setTimeout(r, 10))
        assert.equal(reopened, false, "reopen must wait for the daemon's answer to close")
        answerClose("ok")
        release()
        await Promise.all([old, reopen])
        assert.equal(client.applied ?? 0, 0, "old-session message was applied to the reopened session")
        assert.deepEqual(rev(client), [0, 0])
    }
    {
        const {fns} = loadReal(["hasLoneCarriageReturn"], {})
        assert.equal(fns.hasLoneCarriageReturn("a\rb"), true)
        assert.equal(fns.hasLoneCarriageReturn("a\r"), true)
        assert.equal(fns.hasLoneCarriageReturn("a\r\nb\n"), false)
        assert.equal(fns.hasLoneCarriageReturn("a\u2028b\u0085"), false)
    }
    // A shared tab that VS Code opens by itself (restored by a reload, reopened, another language
    // mode) is joined. The base is the tab's own text, so that others' changes come in; only a dirty
    // tab joins from the text the daemon had, so that what was typed since goes out. Without that text
    // it is not joined: the daemon's answer would delete whatever the daemon never got.
    for (const [isDirty, kept, base] of [
        [false, undefined, "tab"],
        [false, "daemon had", "tab"],
        [true, undefined, undefined],
        [true, "daemon had", "daemon had"],
    ]) {
        const joined = [], messages = []
        const document = {uri: {scheme: "teamtypev", fsPath: "/d/note.txt", toString: () => "teamtypev:/d/note.txt"}, fileName: "/d/note.txt", isDirty, getText: () => "tab"}
        const {fns} = loadReal(["processUserOpen", "activateConfigForTextDocument", "joinSharedDocument", "COPY_FIRST"], {
            opening: new Set(), rememberNativeCleanContent() {}, path: require("node:path"),
            configurations: {t: {rootMarkers: [".m"]}}, findMarkerDirectory: () => "/d",
            findOrCreateClient: () => ({}), clientTracksDocument: () => false, waitForClosedSession: async () => {},
            startSharedSession: async (_client, at, from, content) => joined.push([at, from, content]),
            protocolUri: () => uri, getLines: () => ["tab"], showStatus() {}, keptBases: {get: () => kept},
            vscode: {window: {showErrorMessage(m) { messages.push(m) }}},
        }, file)
        await fns.processUserOpen(document)
        await new Promise((r) => setImmediate(r))
        assert.deepEqual(joined, base ? [[uri, base, "tab"]] : [], `dirty ${isDirty}, kept ${kept}`)
        assert.equal(messages.length, base ? 0 : 1)
        if (!base) assert.match(messages[0], /Copy any text/)
    }
    // A remote edit moves the cursor while it is being applied, before the state has its new text.
    {
        const sent = []
        const client = {
            ot_states: {[uri]: {content: ["ab"]}},
            connection: {sendNotification: (_type, p) => sent.push(p)},
        }
        const lines = ["new first line", "a🥕b"]
        const document = {lineCount: lines.length, lineAt: (n) => ({text: lines[n]})}
        const {fns} = loadReal(
            ["processSelection", "getLines", "vsCodeRangeToTeamtypevRange", "vsCodePositionToTeamtypevPosition", "UTF16CodeUnitOffsetToCharOffset"],
            {
                clientsForDocument: () => [client], protocolUri: () => uri, cursorType: "cursor",
                vscode: {window: {showErrorMessage(m) { assert.fail(m) }}},
            },
            file,
        )
        const position = {line: 1, character: 4}
        fns.processSelection({textEditor: {document}, selections: [{start: position, end: position}]})
        assert.deepEqual(JSON.parse(JSON.stringify(sent[0].ranges[0].end)), {line: 1, character: 3})
    }
    // What is kept for a reload is what the daemon is known to have: from the start of a session, not
    // only once it ends, as the extension host can be killed; an edit without an answer is not in it.
    {
        const kept = new Map(), answers = []
        const client = {
            ot_states: {}, lostCallbacks: new Set(),
            connection: {sendRequest: (type) => new Promise((resolve) => type === "edit" && answers.push(resolve))},
        }
        const {fns} = loadReal(
            ["attachSession", "sendEdit", "syncStart", "syncLocalEdit", "syncAnswered", "keepBase", "wellFormed", "Revision",
                "editsBetween", "changedStretches", "keepLineBreaksWhole", "insideLineBreak", "handoffDelta",
                "MAX_DIFF_COST", "MAX_DIFF_WORK", "MAX_EDITS"],
            {editType: "edit", keptBases: {get: (k) => kept.get(k), update: (k, v) => kept.set(k, v)}},
            file,
        )
        fns.attachSession(client, uri, "daemon has", "daemon has typed")
        assert.equal(kept.get(uri), "daemon has")
        answers[0]("success")
        await new Promise((r) => setImmediate(r))
        assert.equal(kept.get(uri), "daemon has typed")
        fns.sendEdit(client, client.ot_states[uri], {uri, revision: 0, delta: []}, "daemon has typed more")
        assert.equal(kept.get(uri), "daemon has typed")
    }
    // The edits applied are the ones whose result was predicted (a position between CR and LF has none
    // of its own in VS Code), and a daemon edit that VS Code cannot apply is not asked for for ever.
    {
        const applied = [], messages = [], sent = []
        const predicted = [{predicted: true}]
        const document = {uri, version: 1, getText: () => "base", isDirty: true}
        const client = {
            ot_states: {[uri]: {revision: {daemon: 0, editor: 0}, text: "base", sync: {acked: "base", sent: 0, unanswered: []}}},
            connection: {sendRequest: (_type, p) => { sent.push(p); return new Promise(() => {}) }},
        }
        let closed = 0
        const {fns} = loadReal(
            ["processEditFromDaemon", "applyEdit", "sendEdit", "syncLocalEdit", "syncAnswered", "keepBase", "wellFormed",
                "syncDaemonEdit", "COPY_FIRST", "MAX_REJECTED"],
            {
                mutex: new Mutex(), pendingRemote: null, editType: "edit", debug() {}, keptBases: {get() {}, update() {}},
                documentForUri: () => document, processUserClose: () => closed++,
                teamtypevDeltasToVSCodeTextEdits: () => predicted, contentAfterEdits: () => "new",
                vscode: {
                    WorkspaceEdit: class { set(_uri, edits) { this.edits = edits } },
                    workspace: {applyEdit: async (edit) => { applied.push(edit.edits); return false }},
                    window: {showErrorMessage: (m) => messages.push(m)},
                },
            },
            file,
        )
        for (let i = 0; i < 20 && client.ot_states[uri]; i++) {
            await fns.processEditFromDaemon(client, {uri, revision: client.ot_states[uri].revision.editor, delta: []})
        }
        assert.equal(applied[0], predicted)
        assert.deepEqual([applied.length, sent.length, closed, messages.length], [6, 5, 1, 1])
        assert.match(messages[0], /stopped sharing.*Copy any text/)
    }
    console.log("protocol regressions passed")
}
main().catch(e => { console.error(e); process.exitCode = 1 })
