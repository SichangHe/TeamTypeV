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
const v8 = require("node:v8")
const vm = require("node:vm")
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
    const {fns} = loadReal(["editsBetween", "handoffDelta", "changedStretches", "MAX_DIFF_COST", "MAX_DIFF_WORK", "keepLineBreaksWhole", "insideLineBreak", "insideLineBreakOf", "lineBreakSafeEdit", "MAX_EDITS"], {}, file)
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

// The edits of a change event (`editsOfChanges`): one single-operation edit per change, applied one
// after another they give the text after the event, in whatever order VS Code lists the changes.
{
    const {fns} = loadReal(["isHighSurrogate", "isLowSurrogate", "wellFormed", "editsOfChanges", "editsBetween", "handoffDelta", "changedStretches", "MAX_DIFF_COST", "MAX_DIFF_WORK", "keepLineBreaksWhole", "insideLineBreak", "insideLineBreakOf", "lineBreakSafeEdit", "MAX_EDITS"], {}, file)
    const chars = (text) => Array.from(text)
    const offset = (text, p) => {
        const lines = text.split("\n")
        assert.ok(p.line < lines.length && p.character <= [...lines[p.line]].length, "position inside the text")
        return chars(lines.slice(0, p.line).join("\n")).length + (p.line ? 1 : 0) + p.character
    }
    const apply = (text, delta) => {
        assert.equal(delta.length, 1, "one operation per edit")
        const [d] = delta
        const c = chars(text)
        const [a, b] = [offset(text, d.range.start), offset(text, d.range.end)]
        assert.ok(a <= b)
        return c.slice(0, a).join("") + d.replacement + c.slice(b).join("")
    }
    let seed = 99
    const rnd = (n) => ((seed = (seed * 1103515245 + 12345) & 0x7fffffff), (seed >> 8) % n)
    const atoms = ["a", "b", "c", "\n", "\n", "🥕", "é", "字", " "]
    const gen = (max) => Array.from({length: rnd(max)}, () => atoms[rnd(atoms.length)]).join("")
    const utf16Position = (text, at) => {
        const lines = text.slice(0, at).split("\n")
        return {line: lines.length - 1, character: lines.at(-1).length}
    }
    let fast = 0
    for (let i = 0; i < 6000; i++) {
        const before = gen(40)
        // Changes that do not overlap, at code point boundaries, several at one position.
        const cp = chars(before)
        const u16at = (k) => cp.slice(0, k).join("").length
        const changes = []
        let at = 0
        for (let k = 1 + rnd(5); k > 0 && at <= cp.length; k--) {
            const start = rnd(3) ? Math.min(cp.length, at + rnd(8)) : at
            const end = rnd(3) ? start : Math.min(cp.length, start + rnd(4))
            changes.push({s: u16at(start), e: u16at(end), text: gen(4)})
            at = end
        }
        for (let j = changes.length - 1; j > 0; j--) {
            const m = rnd(j + 1)
            ;[changes[j], changes[m]] = [changes[m], changes[j]]
        }
        // The text after: by position, at one position in the order listed, an insertion first.
        // (VS Code does not say which way: both are tried.)
        const flip = rnd(2) ? 1 : -1
        const order = changes
            .map((c, index) => ({...c, index}))
            .sort((x, y) => x.s - y.s || (x.e > x.s) - (y.e > y.s) || flip * (x.index - y.index))
        let after = ""
        let to = 0
        for (const c of order) {
            after += before.slice(to, c.s) + c.text
            to = c.e
        }
        after += before.slice(to)
        const event = changes.map((c) => ({
            range: {start: utf16Position(before, c.s), end: utf16Position(before, c.e)},
            text: c.text,
        }))
        const edits = fns.editsOfChanges(before, event, after)
        let text = before
        for (const edit of edits) {
            text = apply(text, edit.delta)
            assert.equal(text, edit.text, "snapshot of an edit: " + JSON.stringify({before, event, after}))
        }
        assert.equal(text, after, JSON.stringify({before, event, after}))
        const effective = changes.filter((c) => c.s !== c.e || c.text !== "").length
        assert.equal(edits.length, effective, "one edit per change: " + JSON.stringify({before, event, after}))
        fast++
    }
    assert.ok(fast > 5000)
    // Changes at offsets that fall in the middle of a surrogate pair (a half of a character is replaced,
    // or inserted next to the other half). The daemon counts characters and holds no lone surrogate:
    // whatever is sent, applied by its model to what it has, must give the text of the tab with each
    // half as one character, so that both sides agree on every position that follows.
    {
        const wf = fns.wellFormed
        const cpsOf = (text) => Array.from(text)
        const daemonApply = (text, delta) => {
            assert.equal(delta.length, 1)
            const [d] = delta
            const lines = text.split("\n")
            const at = (p) => cpsOf(lines.slice(0, p.line).join("\n")).length + (p.line ? 1 : 0) + p.character
            assert.ok(d.range.start.line < lines.length && d.range.end.line < lines.length, "line exists")
            const c = cpsOf(text)
            return c.slice(0, at(d.range.start)).join("") + wf(d.replacement) + c.slice(at(d.range.end)).join("")
        }
        const pieces = ["a", "b", "\n", "\u{1f955}", "é", "\u{1f600}", "\ud83e", "\udd55"] // the last two: lone halves
        let diverged = 0
        for (let i = 0; i < 6000; i++) {
            const before = Array.from({length: 1 + rnd(12)}, () => pieces[rnd(pieces.length)]).join("")
            const cuts = []
            for (let at = 0, k = 1 + rnd(3); k > 0 && at <= before.length; k--) {
                const start = Math.min(before.length, at + rnd(5))
                const end = Math.min(before.length, start + (rnd(2) ? 0 : rnd(4)))
                cuts.push({s: start, e: end, text: ["", "X", "\ud83e", "\udd55", "\u{1f955}", "\n"][rnd(6)]})
                at = end
            }
            let after = ""
            let to = 0
            for (const c of cuts) {
                after += before.slice(to, c.s) + c.text
                to = c.e
            }
            after += before.slice(to)
            const event = cuts.map((c) => ({
                range: {start: utf16Position(before, c.s), end: utf16Position(before, c.e)},
                text: c.text,
            }))
            const edits = fns.editsOfChanges(before, event, after)
            let daemon = wf(before)
            for (const edit of edits) daemon = daemonApply(daemon, edit.delta)
            const ctx = JSON.stringify({before, event, after})
            assert.equal(daemon, wf(after), "the daemon's text is the tab's, a lone half as U+FFFD: " + ctx)
            assert.equal(cpsOf(daemon).length, cpsOf(after).length, "the same number of characters: " + ctx)
            diverged += cuts.some((c) => /[\ud800-\udfff]/.test(c.text) || (before[c.s] >= "\udc00" && before[c.s] <= "\udfff")) ? 1 : 0
        }
        assert.ok(diverged > 500, "the test reaches changes inside pairs")
    }
    // A change event that does not add up (overlapping, or a result that is not the after text) falls
    // back to the difference of the two texts; still single-operation edits, still the after text.
    {
        const before = "abcdef\nghi"
        const overlap = [
            {range: {start: {line: 0, character: 1}, end: {line: 0, character: 4}}, text: "X"},
            {range: {start: {line: 0, character: 2}, end: {line: 0, character: 5}}, text: "Y"},
        ]
        const after = "aZf\nghi"
        let text = before
        for (const edit of fns.editsOfChanges(before, overlap, after)) text = apply(text, edit.delta)
        assert.equal(text, after)
        assert.equal(fns.editsOfChanges("x", [], "x").length, 0)
    }
}

// Line breaks. The daemon starts a line after each "\n" only, so the CR of a CRLF break is a character
// of the line, and a position between the CR and the LF exists there; VS Code has none. Both
// directions must never need it: what the plugin sends (the difference of two texts, the whole-text
// fallback) must not start or end a change between them, and what the daemon sends must reach a tab.
{
    const names = [
        "editsBetween", "changedStretches", "MAX_DIFF_COST", "MAX_DIFF_WORK", "keepLineBreaksWhole", "insideLineBreak", "insideLineBreakOf", "lineBreakSafeEdit", "MAX_EDITS", "handoffDelta",
        "insideLineBreak", "keepLineBreaksWhole", "insideLineBreakOf", "lineBreakSafeEdit",
        "teamtypevDeltasToVSCodeTextEdits", "teamtypevRangeToVSCodeRange", "teamtypevPositionToVSCodePosition",
        "charOffsetToUTF16CodeUnitOffset", "contentAfterEdits",
    ]
    class P {
        constructor(line, character) {
            this.line = line
            this.character = character
        }
    }
    class R {
        constructor(start, end) {
            this.start = start
            this.end = end
        }
    }
    const vscode = {Position: P, Range: R, TextEdit: {replace: (range, newText) => ({range, newText})}}
    const {fns} = loadReal(names, {vscode}, file)
    const chars = (t) => Array.from(t)
    let seed = 4242
    const rnd = (n) => ((seed = (seed * 1103515245 + 12345) & 0x7fffffff), (seed >> 8) % n)
    // 1. The plugin's edits, in the daemon's model of lines and characters.
    const atoms = ["a", "b", "\r\n", "\r\n", "\n", "\r", "\u{1f955}"]
    const gen = (max) => Array.from({length: rnd(max)}, () => atoms[rnd(atoms.length)]).join("")
    const daemonOffset = (text, p) => {
        const lines = text.split("\n")
        assert.ok(p.line < lines.length && p.character <= chars(lines[p.line]).length, "a position of the daemon")
        return chars(lines.slice(0, p.line).join("\n")).length + (p.line ? 1 : 0) + p.character
    }
    const checkEdits = (before, after, edits) => {
        let text = before
        for (const edit of edits) {
            const [d] = edit.delta
            assert.equal(edit.delta.length, 1)
            const c = chars(text)
            const [s, e] = [daemonOffset(text, d.range.start), daemonOffset(text, d.range.end)]
            const where = JSON.stringify({before, after, text, edit})
            assert.ok(!(c[s - 1] === "\r" && c[s] === "\n"), "starts inside a line break: " + where)
            assert.ok(!(c[e - 1] === "\r" && c[e] === "\n"), "ends inside a line break: " + where)
            text = c.slice(0, s).join("") + d.replacement + c.slice(e).join("")
            assert.equal(text, edit.text, "snapshot")
        }
        assert.equal(text, after)
    }
    let near = 0
    for (let i = 0; i < 8000; i++) {
        const before = gen(14)
        const after = rnd(3) ? gen(14) : before.replace(/\r\n/g, rnd(2) ? "\n" : "\r\n\r\n")
        checkEdits(before, after, fns.editsBetween(before, after))
        // the fallback of one edit for the whole span
        const whole = fns.handoffDelta(before, after)
        if (before !== after) {
            checkEdits(before, after, [{delta: whole, text: after}])
            near++
        } else assert.equal(whole.length, 0)
    }
    assert.ok(near > 6000)
    // The case that a diff gets wrong without care: an inserted line break next to a line break.
    for (const [before, after] of [
        ["a\r\nb", "a\r\n\r\nb"],
        ["a\r\nb", "a\nb"],
        ["a\r\n\r\nb", "a\r\nb"],
        ["\r\n", "\r\n\r\n"],
    ])
        checkEdits(before, after, fns.editsBetween(before, after))

    // 2. The daemon's edits in a tab of VS Code (lines end at CRLF or LF; no lone CR is shared).
    for (const eol of ["\r\n", "\n"]) {
        const document = (text) => {
            const lines = text.split(eol)
            const starts = lines.reduce((acc, l) => [...acc, acc.at(-1) + l.length + eol.length], [0])
            return {
                lineCount: lines.length,
                lineAt: (n) => {
                    if (n < 0 || n >= lines.length) throw new Error("Illegal value for line")
                    return {text: lines[n]}
                },
                getText: () => text,
                offsetAt: (p) => starts[p.line] + Math.min(p.character, lines[p.line].length),
            }
        }
        const pieces = ["a", "b", "\u{1f955}", eol, eol]
        const gen2 = (max) => Array.from({length: rnd(max)}, () => pieces[rnd(pieces.length)]).join("")
        let reached = 0
        for (let i = 0; i < 6000; i++) {
            const text = gen2(12)
            const c = chars(text)
            // changes of the daemon, by character offsets, not overlapping; some inside a CRLF
            const deltas = []
            const lines = text.split("\n")
            const position = (off) => {
                const ls = chars(c.slice(0, off).join("")).join("").split("\n")
                return {line: ls.length - 1, character: chars(ls.at(-1)).length}
            }
            let at = 0
            for (let k = 1 + rnd(3); k > 0 && at <= c.length; k--) {
                const start = Math.min(c.length, at + rnd(6))
                const end = Math.min(c.length, start + (rnd(2) ? 0 : rnd(4)))
                const replacement = ["", "x", "x" + eol, eol, "\u{1f955}"][rnd(5)]
                if (rnd(2) && start === end && start === at && deltas.length) continue
                deltas.push({range: {start: position(start), end: position(end)}, replacement, s: start, e: end})
                at = end
            }
            let expected = ""
            let to = 0
            for (const d of deltas) {
                expected += c.slice(to, d.s).join("") + d.replacement
                to = d.e
            }
            expected += c.slice(to).join("")
            const doc = document(text)
            const edits = fns.teamtypevDeltasToVSCodeTextEdits(doc, deltas.map(({range, replacement}) => ({range, replacement})))
            for (const e of edits)
                for (const q of [e.range.start, e.range.end])
                    assert.ok(q.character <= doc.lineAt(q.line).text.length, "a position of VS Code: " + JSON.stringify({text, deltas, e}))
            assert.equal(fns.contentAfterEdits(doc, edits), expected, JSON.stringify({text, deltas}))
            if (deltas.some((d) => [d.range.start, d.range.end].some((q) => q.line + 1 < lines.length && q.character === chars(lines[q.line]).length))) reached++
        }
        if (eol === "\r\n") assert.ok(reached > 500, `the test reaches positions between CR and LF (${reached})`)
    }
}

// ------------------------------------------------------------------------ simulated daemon (Rust)
// Texts are strings; the daemon counts characters (code points), as Rust `chars()` does.
const cps = (text) => Array.from(text)
const cpLen = (text) => cps(text).length
const baseLen = (op) => op.reduce((n, c) => n + (c.r ?? c.d ?? 0), 0)
const retainTo = (op, len) => (len > baseLen(op) ? [...op, {r: len - baseLen(op)}] : op)
const unitLen = (c) => (c.i !== undefined ? cpLen(c.i) : (c.r ?? c.d))

/** `OTServer::force_apply`: an operation shorter than the text retains the rest. */
function forceApply(text, op) {
    const chars = cps(text)
    const padded = retainTo(op, chars.length)
    if (baseLen(padded) !== chars.length) throw new Error(`cannot apply ${JSON.stringify(op)} to ${JSON.stringify(text)}`)
    let out = ""
    let at = 0
    for (const c of padded) {
        if (c.r !== undefined) out += chars.slice(at, (at += c.r)).join("")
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

/** Line and character (a code point) of the character `offset` of `text`. */
function positionOf(offset, text) {
    const lines = cps(text).slice(0, offset).join("").split("\n")
    return {line: lines.length - 1, character: cpLen(lines.at(-1))}
}
function offsetOf(p, text) {
    const lines = text.split("\n")
    if (p.line >= lines.length || p.character > cpLen(lines[p.line])) throw new Error("position outside the text")
    return lines.slice(0, p.line).reduce((n, l) => n + cpLen(l) + 1, 0) + p.character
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
function diffOp(before, after) {
    if (before === after) return null
    const [a, b] = [cps(before), cps(after)]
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
    const push = (kind, char) => {
        const last = op.at(-1)
        if (kind === "r" && last?.r !== undefined) last.r += 1
        else if (kind === "d" && last?.d !== undefined) last.d += 1
        else if (kind === "i" && last?.i !== undefined) last.i += char
        else op.push(kind === "r" ? {r: 1} : kind === "d" ? {d: 1} : {i: char})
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

/** As `vscode-jsonrpc`: the daemon's errors, and also the library's own for a failed write (code -32099). */
class ResponseError extends Error {
    constructor(error) {
        super(error.message ?? error)
        this.code = error.code ?? -1
    }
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
        if (baseLen(op) > cpLen(this.current)) throw new Error("CRDT change does not fit the current content")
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
// The text of the file. With CRLF line breaks it has blank lines: runs of equal line breaks are where
// a diff can put a change between the CR and the LF.
const baseOf = (eol) => (eol === "\n" ? BASE : "abcdefgh\n\nijklmnop\n\n\nqrstuvwx\n").replaceAll("\n", eol)
// Tokens alternate between one UTF-16 unit and a surrogate pair (an astral character).
const tabToken = (n) => (n % 2 ? String.fromCodePoint(0x1f300 + n) : String.fromCharCode(0x4e00 + n))
const peerToken = (n) => (n % 2 ? String.fromCodePoint(0x1f600 + n) : String.fromCharCode(0x5e00 + n))
/** UTF-16 offset of the code point `index` of `text`. */
const u16 = (text, index) => cps(text).slice(0, index).join("").length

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
        this.exited = false
        this.stdout = {process: this}
        this.stdin = {}
    }
    /** The `exit` event, once. */
    emitExit() {
        if (this.exited) return
        this.exited = true
        this.emit("exit")
    }
    kill() {
        this.dead = true
        setImmediate(() => this.emitExit())
    }
}

/** What `vscode-jsonrpc`'s connection does for the plugin: requests that never settle once closed. */
class Connection {
    constructor(world, process) {
        this.world = world
        this.process = process
        this.closed = false
        this.broken = false
        this.toDaemon = []
        this.toEditor = []
        this.pending = new Map()
        this.handlers = {}
        this.ot = new Map() // uri -> OT, the daemon side
        this.sent = new Map() // uri -> text typed in each edit sent, by number
        this.processed = new Map() // uri -> edits the daemon processed
        this.learned = new Map() // uri -> edits the editor knows the daemon processed
        this.session = new Map() // uri -> number of times it was opened
        this.forgot = new Set() // uris whose OT server the daemon dropped after a refusal
        this.nextId = 1
    }
    listen() {}
    onNotification(name, handler) {
        this.handlers[name] = handler
    }
    sendNotification() {}
    dispose() {
        this.closed = true
        for (const {reject} of this.pending.values()) reject(new ResponseError({code: -32097, message: "Pending response rejected since connection got disposed"}))
        this.pending.clear()
    }
    sendRequest(type, params) {
        if (this.closed) throw new Error("Connection is closed")
        // The process ended, which its `exit` event has not told yet: the write to its pipe fails.
        if (this.broken) return Promise.reject(new ResponseError({code: -32099, message: "Cannot call write after a stream was destroyed"}))
        const method = typeof type === "string" ? type : type.method
        const id = this.nextId++
        const request = {id, method, params: JSON.parse(JSON.stringify(params))}
        if (method === "open") {
            this.sent.set(params.uri, [])
            this.learned.set(params.uri, 0)
            this.processed.set(params.uri, 0)
            this.session.set(params.uri, (this.session.get(params.uri) ?? 0) + 1)
        }
        if (method === "edit") {
            const sent = this.sent.get(params.uri)
            sent.push(params.delta.map((d) => d.replacement).join(""))
            request.n = sent.length
            request.session = this.session.get(params.uri)
        }
        this.toDaemon.push(request)
        return new Promise((resolve, reject) => this.pending.set(id, {resolve, reject, request}))
    }
    get live() {
        return !this.closed && !this.broken && !this.process.dead && this.world.up
    }
}

function makeWorld(seed, {interleave = true, eol = "\n"} = {}) {
    let s = seed
    const rnd = (n) => {
        s = (s + 0x6d2b79f5) | 0
        let t = Math.imul(s ^ (s >>> 15), 1 | s)
        t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t
        return ((t ^ (t >>> 14)) >>> 0) % n
    }
    const world = {
        rnd,
        eol, // the line break of the file: LF, or CRLF, which VS Code counts as one and the daemon as two characters
        base: baseOf(eol),
        up: true,
        text: baseOf(eol), // the daemon's text (CRDT document)
        conns: [],
        timers: new Map(),
        errors: [],
        kept: new Map(), // the workspace state, which a reload keeps
        warnings: [],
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
        nlTyped: 0, // line breaks typed on the tab
        nlDeleted: 0, // line breaks the tab deleted
        refuse: 0, // the daemon refuses its next edits: how many
        refuseOpening: false, // ... also edits of a session being opened
        hang: false, // the daemon accepts connections and never answers
        nRefused: 0,
        nOpens: 0,
        slowDead: [], // connections of a daemon that died, whose process exit is not seen yet
        gapped: false, // an edit was processed and not answered before a death
        doubledBreaks: 0, // line breaks typed in such edits
    }
    const document = {
        uri: {scheme: "teamtypev", toString: () => "teamtypev:/note.txt"},
        version: 1,
        text: baseOf(eol),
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
            return this.text.split(eol).slice(0, p.line).reduce((a, l) => a + l.length + eol.length, 0) + p.character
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
        ResponseError,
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
                setImmediate(() => process.emitExit())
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
        fileKey: (u) => u,
        keptBases: {get: (k) => world.kept.get(k), update: (k, v) => world.kept.set(k, v)},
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
        configurations: {main: {cmd: ["teamtypev", "client"]}},
        opening: new Set(),
        nativeCleanContents: new WeakMap(),
        pendingNativeCleanContents: new WeakMap(),
        sharedContents: new Map(),
        fs: require("node:fs"),
        TextDecoder,
        prepareNativeHandoff: async () => {},
        getLines: (d) => d.getText().split(eol),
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
                showWarningMessage(message) {
                    world.warnings.push(String(message))
                },
                showErrorMessage(message) {
                    world.errors.push(String(message))
                },
            },
        },
    }
    const names = [
        "Client", "fromDaemon", "Revision", "hasTabs", "dropClient", "RETRY_FIRST_MS", "RETRY_LAST_MS", "nextRetryDelayMs",
        "scheduleRetry", "retry", "retryNow", "reconnect", "reconnectTabs", "attachSession", "editsBetween",
        "changedStretches", "MAX_DIFF_COST", "MAX_DIFF_WORK", "keepLineBreaksWhole", "insideLineBreak", "insideLineBreakOf", "lineBreakSafeEdit", "MAX_EDITS", "handoffDelta", "unlessLost", "sendEdit", "syncStart", "syncLocalEdit",
        "syncAnswered", "keepBase", "COPY_FIRST", "syncDaemonEdit", "startSharedSession", "waitForClosedSession", "closingKey",
        "closingDocuments", "closeType", "editType", "processEditFromDaemon", "processUserEdit", "processLocalEdit",
        "processUserClose", "clientsForDocument", "clientTracksDocument", "editsOfChanges", "recover", "NOT_SHARED", "SharedFileSystem", "PROBE_TIMEOUT_MS",
        "isRefusal", "wellFormed", "connectionFailed", "attachWithoutDaemon", "findOrCreateClient", "activateConfigForTextDocument", "openSharedDocument", "hasLoneCarriageReturn",
        "rememberNativeCleanContent",
        "vsCodeRangeToTeamtypevRange", "vsCodePositionToTeamtypevPosition",
        "UTF16CodeUnitOffsetToCharOffset", "teamtypevDeltasToVSCodeTextEdits", "teamtypevRangeToVSCodeRange",
        "teamtypevPositionToVSCodePosition", "charOffsetToUTF16CodeUnitOffset", "contentAfterEdits", "deactivate", "isHighSurrogate", "isLowSurrogate",
    ]
    const {context, fns} = loadReal(names, globals, file)
    context.clients = []
    world.context = context
    world.fns = fns
    world.document = document

    // The tab: an edit changes the text and fires onDidChangeTextDocument (processUserEdit).
    // VS Code positions count UTF-16 units of a line.
    const positionAt = (offset, text) => {
        const lines = text.slice(0, offset).split(eol)
        return new Position(lines.length - 1, lines.at(-1).length)
    }
    const rangeOf = (a, b, text) => new Range(positionAt(a, text), positionAt(b, text))
    world.tabChange = (a, b, text) => {
        const range = rangeOf(a, b, document.text)
        document.text = document.text.slice(0, a) + text + document.text.slice(b)
        document.version += 1
        fns.processUserEdit({document, contentChanges: [{range, text}]})
    }
    /**
     * One event with several changes. `changes` are {a, b, text} in UTF-16 offsets of the text before,
     * not overlapping. VS Code lists them in an order of its own choice (here random) with ranges of
     * the text before the event; changes at one offset take effect in the order listed, insertions
     * before a replacement.
     */
    world.tabChanges = (changes) => {
        const before = document.text
        const listed = [...changes]
        for (let i = listed.length - 1; i > 0; i--) {
            const j = rnd(i + 1)
            ;[listed[i], listed[j]] = [listed[j], listed[i]]
        }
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
                if (message.error) reject(new ResponseError(message.error))
                else {
                    if (request.method === "edit" && request.session === connection.session.get(request.params.uri))
                        learn(connection, request.params.uri, request.n)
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
    world.gapEdits = () => {
        const edits = []
        for (const c of world.liveConnections())
            for (const [u, sent] of c.sent)
                for (let n = (c.learned.get(u) ?? 0) + 1; n <= (c.processed.get(u) ?? 0); n++) edits.push(sent[n - 1])
        return edits
    }
    world.gap = () => new Set(world.gapEdits().flatMap((text) => cps(text)).filter((ch) => world.typed.has(ch)))
    world.die = () => {
        world.nDeaths++
        world.refuse = 0
        for (const ch of world.gap()) world.doubled.add(ch)
        const edits = world.gapEdits()
        world.gapped ||= edits.length > 0
        world.doubledBreaks += edits.join("").split("\n").length - 1
        const live = world.liveConnections()
        world.up = false
        for (const c of live) {
            c.closed = true
            c.toDaemon = []
            c.toEditor = []
            c.process.dead = true
            c.process.emitExit()
        }
    }
    /** The daemon is gone but the plugin has not seen the process exit: writes fail, nothing arrives. */
    world.dieSlow = () => {
        world.nDeaths++
        world.refuse = 0
        for (const ch of world.gap()) world.doubled.add(ch)
        const edits = world.gapEdits()
        world.gapped ||= edits.length > 0
        world.doubledBreaks += edits.join("").split("\n").length - 1
        const live = world.liveConnections()
        world.up = false
        for (const c of live) {
            c.broken = true
            c.toDaemon = []
            c.toEditor = []
            world.slowDead.push(c)
        }
    }
    /** The plugin sees the processes exit. */
    world.finishDeaths = async () => {
        const dead = world.slowDead.splice(0)
        for (const c of dead) {
            c.closed = true
            c.process.dead = true
            c.process.emitExit()
        }
        if (dead.length) await flush()
        return dead.length > 0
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
        } else if (method === "save") {
            // Like the daemon: a file this editor has not open is not shared by it.
            if (!connection.ot.has(params.uri)) return respond("File is not shared by this editor")
            respond()
        } else if (method === "open") {
            world.nOpens++
            const ot = new OT(params.content)
            connection.ot.set(params.uri, ot)
            connection.forgot.delete(params.uri)
            connection.processed.set(params.uri, 0)
            const op = diffOp(params.content, world.text)
            respond()
            if (op) notify([ot.applyCrdtChange(op)])
            if (ot.current !== world.text) world.violations.push("open: OT text differs from the daemon text")
        } else if (method === "edit") {
            const ot = connection.ot.get(params.uri)
            // Refused like the daemon does: an edit that does not fit ("Invalid edit"), and the file is
            // forgotten for this editor; what follows finds no file. Not an edit of a session still opening.
            const state = world.context.clients.find((c) => c.connection === connection)?.ot_states[params.uri]
            if (ot && world.refuse && (!state?.opening || world.refuseOpening)) {
                world.refuse--
                world.nRefused++
                connection.ot.delete(params.uri)
                connection.forgot.add(params.uri)
                return respond("Invalid edit")
            }
            if (!ot && connection.forgot.has(params.uri)) return respond("File not found")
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

/**
 * Opens the tab as `openSharedDocument` does, then lets the daemon answer. `early`: the daemon dies
 * after the client was chosen and before the tab is attached to it, at once ("fast") or without the
 * plugin having seen the process exit ("slow").
 */
async function openTab(world, early) {
    const {context, fns, document} = world
    const client = new fns.Client("teamtypev", ["teamtypev", "client"], directory)
    context.clients = [client]
    if (early === "fast") world.die()
    if (early === "slow") world.dieSlow()
    await flush()
    const started = fns.startSharedSession(client, uri, world.base, world.base, async () => {})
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
    // Line breaks: those of the text, the typed and not the deleted ones; typed ones of the gap may be twice.
    if (world.eol === "\r\n") assert.ok(!/\r(?!\n)|(?<!\r)\n/.test(text), `${ctx} only whole CRLF line breaks: ${JSON.stringify(text)}`)
    const breaks = count("\n")
    const exact = world.base.split(world.eol).length - 1 + world.nlTyped - world.nlDeleted
    assert.ok(
        breaks >= exact && breaks <= exact + world.doubledBreaks,
        `${ctx} line breaks ${breaks}, expected ${exact}`,
    )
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
        await world.finishDeaths()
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
        const started = w.fns.startSharedSession(client, uri, w.base, w.base, async () => {})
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
    // The daemon refuses an edit: the tab is opened again from what the daemon is known to have, on
    // the same client; the refused text arrives once, and the person is told once.
    {
        const w = makeWorld(11)
        const client = await openTab(w)
        const token = tabToken(910)
        w.typed.add(token)
        w.refuse = 1
        tabEdit(w, 3, token)
        tabEdit(w, 4, tabToken(912)) // sent behind the refused one: "File not found"
        w.typed.add(tabToken(912))
        await w.deliverAll()
        assert.equal(w.nRefused, 1)
        assert.equal(w.nOpens, 2, "opened once more")
        assert.equal(w.conns.length, 1, "on the same connection")
        assert.equal(w.context.clients[0], client)
        check(w, "refused edit")
        assert.equal(w.warnings.length, 1, w.warnings.join("|"))
        assert.match(w.warnings[0], /refused an edit.*your text is kept/)
        assert.equal(w.text, w.tabText())
    }
    // A refusal right after the new open stops, with one message; it does not open again and again.
    {
        const w = makeWorld(12)
        const client = await openTab(w)
        const token = tabToken(914)
        w.typed.add(token)
        w.refuse = 5
        w.refuseOpening = true
        tabEdit(w, 3, token)
        await w.deliverAll()
        assert.equal(w.nRefused, 2)
        assert.equal(w.nOpens, 2, "no third open")
        assert.equal(w.errors.length, 1, w.errors.join("|"))
        assert.match(w.errors[0], /Close this tab and reopen/)
        assert.equal(w.kept.get(uri), w.base, "kept for a reload: the daemon got none of the refused edits")
        assert.ok(!(uri in client.ot_states), "the tab is not kept attached")
        // Typing on does not send anything or throw.
        tabEdit(w, 3, "x")
        await w.deliverAll()
        assert.equal(w.nOpens, 2)
    }
    // A save the daemon answers with "not shared by this editor" is recovered like a refused edit.
    {
        const w = makeWorld(13)
        const client = await openTab(w)
        const token = tabToken(916)
        w.typed.add(token)
        tabEdit(w, 3, token)
        await w.deliverAll()
        w.conns[0].ot.delete(uri) // the daemon has forgotten this editor's file
        w.conns[0].forgot.add(uri)
        const system = new w.fns.SharedFileSystem()
        const saving = system.writeFile(w.document.uri)
        for (let i = 0; i < 6; i++) {
            await w.deliverAll()
            await flush()
        }
        await saving // resolves: nothing for VS Code to show
        assert.deepEqual(w.errors, [])
        assert.equal(w.nOpens, 2)
        check(w, "save refused")
        assert.equal(w.context.clients[0], client)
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
    // The daemon dies after the first request of opening a file was written: the opening ends (it is
    // silent: the status bar says TeamTypeV is not running), and the file can be opened again.
    {
        const w = makeWorld(18)
        const file = path.join(require("node:os").tmpdir(), `reconnect-open-${process.pid}.txt`)
        require("node:fs").writeFileSync(file, BASE)
        const native = {
            uri: {scheme: "file", fsPath: file, toString: () => "file:///native.txt", with: () => "teamtypev:/native.txt"},
            isDirty: false,
            version: 1,
            getText: () => BASE,
        }
        w.hang = true
        const run = w.fns.activateConfigForTextDocument("main", native, directory)
        await flush()
        assert.equal(w.conns.length, 1)
        w.die()
        const result = await Promise.race([run.then(() => "returned"), flush().then(() => "hung")])
        require("node:fs").rmSync(file)
        assert.equal(result, "returned", "opening a file must not hang when the daemon dies")
        assert.deepEqual(w.errors, [])
        assert.equal(w.context.opening.size, 0, "the file can be opened again")
    }
    // The daemon dies between choosing the client for a file and attaching the tab to it: the tab is
    // kept by the client that is to reconnect, and is shared when the daemon runs again.
    for (const early of ["fast", "slow"]) {
        const w = makeWorld(early === "fast" ? 19 : 20)
        const client = await openTab(w, early)
        assert.equal(tabClients(w).length, 1, early + ": a client holds the tab")
        assert.ok(w.context.clients.includes(client), early + ": the client is kept")
        const token = tabToken(920)
        w.typed.add(token)
        tabEdit(w, 3, token) // typed while there is no daemon
        await settle(w, early + " death before attaching")
        check(w, early + " death before attaching")
    }
    // A write to the pipe of a process that ended fails before its exit is seen. That is no refusal of
    // the daemon: the tab keeps its text, nobody is told, and it reconnects when the daemon is back.
    {
        const w = makeWorld(21)
        const client = await openTab(w)
        w.dieSlow()
        const token = tabToken(922)
        w.typed.add(token)
        tabEdit(w, 3, token)
        await flush()
        await w.finishDeaths()
        assert.ok(client.lost)
        assert.deepEqual(w.errors, [])
        assert.equal(tabClients(w).length, 1)
        await settle(w, "pipe write failed")
        check(w, "pipe write failed")
        assert.equal(w.nOpens, 2, "one open on the first client, one on the new one; no re-open in between")
    }
    // The same for the client that was just taken over by the reconnect, when its process ends while
    // the tabs are attached.
    {
        const w = makeWorld(22)
        await openTab(w)
        const token = tabToken(924)
        w.typed.add(token)
        tabEdit(w, 3, token)
        w.die()
        w.start()
        const release = await w.context.mutex.acquire()
        await w.retryNow()
        await w.deliverAll() // the probe is answered; the attempt waits for the mutex
        w.dieSlow()
        release()
        await flush()
        assert.deepEqual(w.errors, [], "a failed write is no reason to give up the tab")
        assert.equal(tabClients(w).length, 1)
        await settle(w, "new client broke while attaching")
        check(w, "new client broke while attaching")
    }
    // Closing a tab when the connection is closed but the exit is not seen yet does not throw.
    {
        const w = makeWorld(23)
        const client = await openTab(w)
        w.conns[0].closed = true
        w.fns.processUserClose(w.document)
        assert.ok(!(uri in client.ot_states))
        await flush()
        w.context.clients.forEach((c) => c.process.emitExit())
        await flush()
        assert.equal(w.context.clients.length, 0)
        assert.deepEqual(w.errors, [])
    }
    // A lone half of a surrogate pair in the tab is never sent: the daemon's JSON has none, and it
    // would refuse the message.
    {
        const w = makeWorld(24)
        await openTab(w)
        w.tabChange(3, 3, "\ud83e")
        const [request] = w.conns[0].toDaemon
        assert.equal(request.method, "edit")
        assert.equal(request.params.delta[0].replacement, "\ufffd")
        assert.deepEqual(w.errors, [])
    }
    // Closing the last tab of a lost client while a probe waits for an answer kills the probe.
    {
        const w = makeWorld(17)
        const client = await openTab(w)
        w.die()
        w.start()
        w.hang = true
        await w.fireTimer()
        const probe = client.probe
        assert.ok(probe && !probe.process.dead)
        w.fns.processUserClose(w.document)
        assert.ok(probe.process.dead, "the probe is killed when its tabs are closed")
        await flush()
        assert.equal(w.timers.size, 0)
        assert.deepEqual(w.errors, [])
        assert.equal(w.inflight, 0)
        assert.equal(w.context.clients.length, 0)
    }
    // Waiting for a request or for the loss of the client leaves nothing behind once the request is
    // answered: a save runs on every keystroke and the client lives for the whole session.
    {
        const w = makeWorld(16)
        const client = await openTab(w)
        v8.setFlagsFromString("--expose-gc")
        const gc = vm.runInNewContext("gc")
        const heap = () => (gc(), process.memoryUsage().heapUsed)
        await w.fns.unlessLost(client, Promise.resolve())
        const before = heap()
        for (let i = 0; i < 150000; i++) await w.fns.unlessLost(client, Promise.resolve())
        const grown = heap() - before
        assert.ok(grown < 8 * 1024 * 1024, `150000 settled waits kept ${(grown / 1024 / 1024).toFixed(1)} MB`)
        // A wait that is pending when the client is lost still ends, and one that rejects still rejects.
        let rejectIt
        const pending = w.fns.unlessLost(client, new Promise((_, reject) => (rejectIt = reject)))
        const rejected = assert.rejects(pending, /nope/)
        rejectIt(new Error("nope"))
        await rejected
        const stuck = w.fns.unlessLost(client, new Promise(() => {}))
        w.die()
        assert.equal(await stuck, false)
        assert.equal(await w.fns.unlessLost(client, new Promise(() => {})), false, "a lost client ends the wait at once")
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
/**
 * Several changes at once, in code points of the tab's text; a deletion never takes a typed token.
 * With `lines` the changes add and remove line breaks.
 */
function randomChanges(w, count, lines) {
    const {rnd, eol} = w
    const deletable = (c) => isOriginal(c) || (lines && c === eol)
    const text = w.tabText()
    // Units of the tab's text: a character, or a whole line break (VS Code has no position inside one).
    const units = []
    const unitCp = [] // the character offset of each unit
    const all = cps(text)
    for (let i = 0; i < all.length; i++) {
        unitCp.push(i)
        if (all[i] === "\r" && all[i + 1] === "\n") (units.push("\r\n"), i++)
        else units.push(all[i])
    }
    unitCp.push(all.length)
    const changes = [] // {s, e, text} in units, by position
    let cursor = 0
    for (let k = 0; k < count; k++) {
        const last = changes.at(-1)
        let start = Math.min(units.length, cursor + (rnd(3) === 0 ? 0 : rnd(Math.min(units.length - cursor, 12) + 1)))
        let end = start
        if (last && rnd(4) === 0) start = end = last.s // an insertion at the position of the change just made
        else if (rnd(2)) while (end - start < 1 + rnd(3) && end < units.length && deletable(units[end])) end++
        let inserted = ""
        if (end === start || rnd(2)) {
            const token = () => w.newToken(tabToken, w.typed)
            const forms = [() => token(), () => token() + token(), () => token(), () => token() + token(), () => token()]
            if (lines) forms.push(() => token() + eol, () => eol + token(), () => eol)
            inserted = forms[rnd(forms.length)]()
        }
        for (let i = start; i < end; i++) {
            if (units[i] === eol) w.nlDeleted++
            else w.deleted.add(units[i])
        }
        w.nlTyped += inserted.split(eol).length - 1
        changes.push({s: start, e: end, text: inserted})
        cursor = Math.max(cursor, end)
    }
    return changes.map((c) => ({a: u16(text, unitCp[c.s]), b: u16(text, unitCp[c.e]), text: c.text}))
}

// Texts are compared by diff at a reconnect (the daemon's `open` diffs from the editor's text, the
// plugin diffs from the last text the daemon is known to have). A diff cannot tell equal characters
// apart, so with line breaks typed and deleted, a peer's deletion or the unanswered edits of a
// death can end up repeated or undone, which no plugin can prevent. Scenarios of the first kind
// (`lines`) therefore have no deaths and only peers that insert; the others never touch line breaks.
async function scenario(seed) {
    // Every fifth file has CRLF line breaks: one position for VS Code, two characters for the daemon.
    const eol = seed % 5 === 2 ? "\r\n" : "\n"
    const lines = seed % 3 === 0 || eol === "\r\n"
    const w = makeWorld(seed, {eol})
    const {rnd} = w
    // A place for an insertion: never between the CR and the LF of a line break, where a person cannot be.
    const placeIn = (text) => {
        const all = cps(text)
        for (;;) {
            const at = rnd(all.length + 1)
            if (!(all[at - 1] === "\r" && all[at] === "\n")) return at
        }
    }
    // Some tabs open while the daemon dies: between the client being chosen and the tab attached.
    await openTab(w, seed % 7 === 0 ? (seed % 2 ? "fast" : "slow") : undefined)
    const ctx = `seed ${seed}`
    // The tab's changes since the daemon last knew its text stay below the limit of stretches that
    // `editsBetween` sends one by one; the coarser edit for more is tested on its own.
    let changesLeft = 30
    const originalAt = (text) => {
        const at = cps(text)
            .map((c, i) => (isOriginal(c) ? i : -1))
            .filter((i) => i >= 0)
        return at.length ? at[rnd(at.length)] : -1
    }
    for (let step = 0; step < 70; step++) {
        const kind = rnd(20)
        const where = `${ctx} step ${step} kind ${kind}`
        if (kind <= 3 || (kind >= 13 && kind <= 15)) {
            if (changesLeft <= 0) continue
        }
        if (kind <= 2) {
            changesLeft--
            const at = u16(w.tabText(), placeIn(w.tabText()))
            tabEdit(w, at, w.newToken(tabToken, w.typed))
        } else if (kind === 3) {
            const at = originalAt(w.tabText())
            if (at >= 0) {
                changesLeft--
                const c = cps(w.tabText())[at]
                w.deleted.add(c)
                tabEdit(w, u16(w.tabText(), at), rnd(2) ? "" : w.newToken(tabToken, w.typed), 1)
            }
        } else if (kind <= 7) await w.deliverSome()
        else if (kind === 8) {
            if (lines || rnd(2)) {
                const at = placeIn(w.text)
                const token = w.newToken(peerToken, w.peers)
                // A peer also adds line breaks (only where nobody deletes any: see above).
                const inserted = lines && rnd(3) === 0 ? (rnd(2) ? token + w.eol : w.eol + token) : token
                if (inserted !== token) w.nlTyped++
                w.peerChange([{r: at}, {i: inserted}])
            } else {
                const at = originalAt(w.text)
                if (at >= 0) {
                    w.deleted.add(cps(w.text)[at])
                    w.peerChange([{r: at}, {d: 1}])
                }
            }
        } else if (kind === 9) {
            if (!lines && w.up && w.nDeaths < 3 && rnd(2)) {
                // The gap repeats characters; a second one on top would repeat repeated characters,
                // which the diff of equal characters cannot tell apart. One gap per scenario.
                if (w.gapped && w.gapEdits().length) await w.deliverAll()
                // Some deaths are not seen at once: writes to the pipe fail before the exit is.
                if (rnd(3) === 0) w.dieSlow()
                else w.die()
            }
        } else if (kind === 10) {
            if (!w.up) w.start()
        } else if (kind === 11) await w.fireTimer()
        else if (kind === 12) await w.retryNow()
        else if (kind <= 15) {
            const count = Math.min(1 + rnd(5), changesLeft)
            changesLeft -= count
            w.tabChanges(randomChanges(w, count, lines))
        }
        else if (kind === 16) {
            if (w.up) w.refuse = 1 // the daemon refuses the next edit it gets
        } else if (kind === 17) await w.finishDeaths()
        else await w.deliverSome()
        await flush()
        assert.deepEqual(w.errors, [], where + " error messages")
        assert.deepEqual(w.violations, [], where + " refused requests")
    }
    await settle(w, ctx)
    check(w, ctx)
    return {deaths: w.nDeaths, gaps: w.gapped ? 1 : 0, refusals: w.nRefused}
}

async function main() {
    await cases()
    let [deaths, gaps, refusals] = [0, 0, 0]
    const n = Number(process.env.SEEDS ?? 400)
    for (let seed = 1; seed <= n; seed++) {
        const result = await scenario(seed)
        deaths += result.deaths
        gaps += result.gaps
        refusals += result.refusals
    }
    assert.ok(deaths > n / 3, "the scenarios must kill the daemon often enough")
    assert.ok(gaps > n / 50, "the scenarios must reach the documented gap sometimes")
    assert.ok(refusals > n / 5, "the scenarios must make the daemon refuse edits often enough")
    console.log(`reconnect: ok (${n} random scenarios, ${deaths} daemon deaths, ${gaps} with the documented gap, ${refusals} refused edits)`)
}
main().catch((e) => {
    console.error(e)
    process.exitCode = 1
})
