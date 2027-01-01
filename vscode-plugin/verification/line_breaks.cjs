// SPDX-License-Identifier: AGPL-3.0-or-later
// The daemon starts a line after each "\n" only, so the CR of a CRLF break is a character of the line,
// and it can name a position between the CR and the LF; VS Code has none. The REAL functions of
// src/extension.ts apply the daemon's edits to a tab all the same.
const assert = require("node:assert/strict")
const path = require("node:path")
const {loadReal} = require("./real.cjs")

const file = process.env.EXT_FILE ?? path.join(__dirname, "../src/extension.ts")
{
    const names = [
        "insideLineBreak",
        "insideLineBreakOf",
        "lineBreakSafeEdit",
        "teamtypevDeltasToVSCodeTextEdits",
        "teamtypevRangeToVSCodeRange",
        "teamtypevPositionToVSCodePosition",
        "charOffsetToUTF16CodeUnitOffset",
        "contentAfterEdits",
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
            const edits = fns.teamtypevDeltasToVSCodeTextEdits(
                doc,
                deltas.map(({range, replacement}) => ({range, replacement})),
            )
            for (const e of edits)
                for (const q of [e.range.start, e.range.end])
                    assert.ok(
                        q.character <= doc.lineAt(q.line).text.length,
                        "a position of VS Code: " + JSON.stringify({text, deltas, e}),
                    )
            assert.equal(fns.contentAfterEdits(doc, edits), expected, JSON.stringify({text, deltas}))
            if (
                deltas.some((d) =>
                    [d.range.start, d.range.end].some(
                        (q) => q.line + 1 < lines.length && q.character === chars(lines[q.line]).length,
                    ),
                )
            )
                reached++
        }
        if (eol === "\r\n") assert.ok(reached > 500, `the test reaches positions between CR and LF (${reached})`)
    }
    // 2 insertions at 1 point keep their order, as VS Code applies them.
    const at = new P(0, 1)
    const two = [new R(at, at), new R(at, at)].map((range, i) => ({range, newText: "12"[i]}))
    assert.equal(fns.contentAfterEdits({getText: () => "ab", offsetAt: (p) => p.character}, two), "a12b")
    console.log("line breaks: ok")
}
