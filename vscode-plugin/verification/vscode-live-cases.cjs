// SPDX-License-Identifier: AGPL-3.0-or-later
// Runs inside VS Code; see `vscode-live.cjs`.
const assert = require("node:assert/strict")
const fs = require("node:fs")
const path = require("node:path")
const vscode = require("vscode")

const root = process.env.TTV_ROOT
const FILE = "file.txt"
const ODD = "odd (1) [x]@+=,&!'.txt"
const sleep = (ms) => new Promise((resolve) => setTimeout(resolve, ms))

async function until(what, check) {
    const deadline = Date.now() + 8000
    while (!(await check())) {
        if (Date.now() > deadline) throw new Error(`Timed out: ${what}`)
        await sleep(100)
    }
}

/** The second person's file: their daemon writes what arrives, and shares what they write. */
const theirs = (name) => fs.readFileSync(path.join(root, "b", name), "utf8")
const theyAdd = (name, line) => fs.appendFileSync(path.join(root, "b", name), line + "\n")
const shared = (name) =>
    vscode.workspace.textDocuments.find((doc) => doc.uri.scheme === "teamtypev" && path.basename(doc.uri.path) === name)

async function open(directory, name) {
    await vscode.window.showTextDocument(vscode.Uri.file(path.join(root, directory, name)), {preview: false})
    await until(`${name} is shared`, () => shared(name))
    await sleep(1000)
    return vscode.window.showTextDocument(shared(name), {preview: false})
}

/** Both directions work: what the second person writes arrives, and what is typed here reaches them. */
async function inSync(name, tag) {
    theyAdd(name, `theirs-${tag}`)
    await until(`their line arrives (${tag})`, () => shared(name)?.getText().includes(`theirs-${tag}`))
    const editor = await vscode.window.showTextDocument(shared(name), {preview: false})
    assert.ok(await editor.edit((edit) => edit.insert(new vscode.Position(0, 0), `mine-${tag}\n`)))
    await until(`both have the same text (${tag})`, () => theirs(name) === shared(name).getText())
}

const cases = {
    first: {
        "3: a workspace opened through a symlink receives others' edits": async () => {
            await open("link", FILE)
            await inSync(FILE, "symlink")
        },
        "3: a file with ()[]@+=,&!' in its name receives others' edits": async () => {
            await open("a", ODD)
            await inSync(ODD, "odd")
        },
        "1: several cursors at once": async () => {
            const editor = await open("link", FILE)
            const ends = [0, 1, 2].map((line) => editor.document.lineAt(line).range.end)
            assert.ok(await editor.edit((edit) => ends.forEach((end, i) => edit.insert(end, ` <${i}>`))))
            await until("they have the three changes", () => theirs(FILE) === editor.document.getText())
            await inSync(FILE, "after-cursors")
        },
        "5: spaces at the end of a line stay while typing": async () => {
            const editor = await open("link", FILE)
            assert.ok(await editor.edit((edit) => edit.insert(new vscode.Position(0, 0), "typing   \n")))
            await sleep(2000)
            assert.equal(editor.document.lineAt(0).text, "typing   ")
            await until("they have the spaces", () => theirs(FILE).startsWith("typing   \n"))
        },
        "5: an explicit save works after others' edits": async () => {
            const editor = await open("link", FILE)
            await inSync(FILE, "save")
            assert.ok(await editor.document.save())
            assert.equal(editor.document.isDirty, false)
        },
        "5: closing without saving takes back nobody's text": async () => {
            const editor = await open("link", FILE)
            await inSync(FILE, "unsaved")
            const text = editor.document.getText()
            await vscode.commands.executeCommand("workbench.action.revertAndCloseActiveEditor")
            await sleep(2000)
            assert.equal(theirs(FILE), text)
            assert.equal((await open("link", FILE)).document.getText(), text)
        },
        "4: after changing the language mode": async () => {
            await open("link", FILE)
            await vscode.languages.setTextDocumentLanguage(shared(FILE), "markdown")
            await sleep(1000)
            await inSync(FILE, "language")
        },
        "4: after closing and reopening the tab": async () => {
            const editor = await open("link", FILE)
            await vscode.commands.executeCommand("workbench.action.revertAndCloseActiveEditor")
            await sleep(1000)
            theyAdd(FILE, "theirs-while-closed")
            await vscode.commands.executeCommand("workbench.action.reopenClosedEditor")
            await sleep(1000)
            assert.ok(editor)
            await inSync(FILE, "reopened")
            assert.equal(shared(FILE).getText().split("theirs-while-closed").length, 2, "their line once")
        },
    },
    reloaded: {
        "4: a shared tab restored by a reload": async () => {
            // Nothing is opened here: the tab comes back by itself, as the second person left it.
            await until("the tab is restored", () => shared(FILE))
            await sleep(2000)
            await inSync(FILE, "reloaded")
            assert.equal(shared(FILE).getText().split("theirs-while-away").length, 2, "their line once")
        },
    },
}

/** Runs once before the reload of the window and once after it, which the results file tells apart. */
exports.run = async () => {
    const results = path.join(root, "results")
    const session = fs.existsSync(results) ? "reloaded" : "first"
    for (const [name, run] of Object.entries(cases[session])) {
        try {
            await run()
            fs.appendFileSync(results, `ok    ${name}\n`)
        } catch (error) {
            fs.appendFileSync(results, `FAIL  ${name}: ${String(error.message).split("\n")[0]}\n`)
        }
    }
    if (session === "first") {
        await open("link", FILE).catch(() => {})
        theyAdd(FILE, "theirs-before-reload")
        await sleep(1000)
        // What they write while the window is down arrives when the restored tab is joined.
        setTimeout(() => theyAdd(FILE, "theirs-while-away"), 100)
        await sleep(200)
        await vscode.commands.executeCommand("workbench.action.reloadWindow")
    } else {
        fs.appendFileSync(results, "end\n")
        await vscode.commands.executeCommand("workbench.action.quit")
    }
}
