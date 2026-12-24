// SPDX-License-Identifier: AGPL-3.0-or-later
// The undo history of a shared tab (src/history.ts): random edits by the user (lower case) and by
// others (upper case), with undo and redo in between.
const assert = require("node:assert/strict")
const fs = require("node:fs")
const path = require("node:path")
const ts = require("typescript")

const source = fs.readFileSync(process.env.HISTORY_FILE ?? path.join(__dirname, "../src/history.ts"), "utf8")
const loaded = {exports: {}}
new Function("module", "exports", ts.transpileModule(source, {compilerOptions: {module: "commonjs", target: "ES2022"}}).outputText)(loaded, loaded.exports)
const {History, opOf, apply, invert, compose, transform} = loaded.exports

let seed = 1
const random = (n) => (seed = (seed * 48271) % 2147483647) % n
const word = (letters) => Array.from({length: 1 + random(4)}, () => letters[random(letters.length)]).join("")
const splice = (text, {start, end, text: added}) => text.slice(0, start) + added + text.slice(end)
const theirs = (text) => text.replace(/[^A-Z]/g, "")

function step(history, kind) {
    const next = history.next(kind)
    if (!next) return false
    const before = theirs(history.text)
    history.done(kind)
    assert.equal(history.text, next.text)
    assert.equal(theirs(history.text), before, `${kind} changed what others typed`)
    return true
}

// The user's undo gives their text back.
{
    const history = new History("ab\n")
    history.local([{start: 2, end: 2, text: "x"}], "abx\n", 0)
    history.remote([{start: 3, end: 3, text: "THEIRS"}], "abxTHEIRS\n")
    step(history, "undo")
    assert.equal(history.text, "abTHEIRS\n")
    step(history, "redo")
    assert.equal(history.text, "abxTHEIRS\n")
    step(history, "undo")
    assert.equal(step(history, "undo"), false)
}
// Typing is undone word by word, also when others type meanwhile, and an input method's text at once.
{
    const history = new History("")
    const type = (text, start = history.text.length, end = start, now = 0) =>
        history.local([{start, end, text}], splice(history.text, {start, end, text}), now)
    for (const char of "one two") type(char)
    history.remote([{start: 0, end: 0, text: "T\n"}], "T\n" + history.text)
    type("s")
    step(history, "undo")
    assert.equal(history.text, "T\none")
    step(history, "undo")
    assert.equal(history.text, "T\n")
    type("n")
    type("ni", 2, 3)
    type("你", 2, 4)
    step(history, "undo")
    assert.equal(history.text, "T\n")
    type("a")
    type("b", undefined, undefined, 5000)
    step(history, "undo")
    assert.equal(history.text, "T\na")
}
// Typing a bracket over the one VS Code had closed changes nothing, so it is no step.
{
    const history = new History("()")
    history.local([{start: 1, end: 1, text: "x"}], "(x)")
    history.local([{start: 2, end: 3, text: ")"}], "(x)")
    step(history, "undo")
    assert.equal(history.text, "()")
}
// Several cursors type one word together. An emoji is replaced whole.
{
    const history = new History("a\nb\n")
    history.local([{start: 1, end: 1, text: "x"}, {start: 3, end: 3, text: "x"}], "ax\nbx\n", 0)
    history.remote([{start: 0, end: 0, text: "T"}], "Tax\nbx\n")
    history.local([{start: 6, end: 6, text: "y"}, {start: 3, end: 3, text: "y"}], "Taxy\nbxy\n", 0)
    step(history, "undo")
    assert.equal(history.text, "Ta\nb\n")
    const emoji = new History("😀")
    emoji.local([{start: 0, end: 2, text: "😁"}], "😁")
    assert.deepEqual(emoji.next("undo").changes, [{start: 0, end: 2, text: "😀"}])
}
for (let run = 0; run < 20000; run++) {
    // The edits themselves: undoing, joining and reordering.
    const text = word("abcdef") + word("abcdef")
    const change = (length, letters) => {
        const start = random(length + 1)
        return {start, end: start + random(length - start + 1), text: random(3) ? word(letters) : ""}
    }
    const a = opOf([change(text.length, "uvw")], text.length)
    const after = apply(text, a)
    const b = opOf([change(after.length, "xyz")], after.length)
    const c = opOf([change(text.length, "XYZ")], text.length)
    assert.equal(apply(after, invert(text, a)), text)
    assert.equal(apply(text, compose(a, b)), apply(after, b))
    const [a2, c2] = transform(a, c)
    assert.equal(apply(apply(text, c), a2), apply(after, c2))
}
for (let run = 0; run < 3000; run++) {
    const initial = word("0123") + "\n" + word("0123")
    const history = new History(initial)
    let expected = initial // what the text is if only the others edit
    const insertsOnly = run % 2 === 0
    for (let i = 0; i < 25; i++) {
        const text = history.text
        const start = random(text.length + 1)
        const kind = random(6)
        if (kind < 3) {
            // The user deletes only text that is not of others, to compare at the end.
            let end = start
            while (end < text.length && end < start + 3 && !/[A-Z]/.test(text[end])) end++
            const change = {start, end: random(2) ? end : start, text: random(4) ? word("abc \n") : ""}
            history.local([change], splice(text, change), i)
        } else if (kind === 3) {
            const change = {start, end: insertsOnly ? start : Math.min(text.length, start + random(3)), text: word("ABC")}
            history.remote([change], splice(text, change))
            expected += change.text
        } else step(history, kind === 4 ? "undo" : "redo")
    }
    while (step(history, "undo"));
    if (!insertsOnly) continue
    // Nothing of the user is left, and everything else is.
    const sorted = (text) => [...text].sort().join("")
    assert.equal(sorted(history.text), sorted(expected))
    assert.equal(history.text.replace(/[A-Z]/g, ""), initial)
}
console.log("undo history: all checks passed")
