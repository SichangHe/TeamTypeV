// SPDX-License-Identifier: AGPL-3.0-or-later
// Runs inside VS Code; see `vscode-live.cjs`.
const assert = require("node:assert/strict")
const fs = require("node:fs")
const path = require("node:path")
const {spawn} = require("node:child_process")
const vscode = require("vscode")

const root = process.env.TTV_ROOT
const FILE = "file.txt"
const ODD = "odd (1) [x]@+=,&!'.txt"
const sleep = (ms) => new Promise((resolve) => setTimeout(resolve, ms))

async function until(what, check, timeoutMs = 8000, tell = () => "") {
    const deadline = Date.now() + timeoutMs
    while (!(await check())) {
        if (Date.now() > deadline) throw new Error(`Timed out: ${what}${tell()}`)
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

/** Both texts, on 1 line, as the results file keeps only the first of an error. */
const both = (name) => ` ${JSON.stringify({here: shared(name)?.getText(), theirs: theirs(name)})}`

/** Both directions work: what the second person writes arrives, and what is typed here reaches them. */
async function inSync(name, tag) {
    theyAdd(name, `theirs-${tag}`)
    await until(`their line arrives (${tag})`, () => shared(name)?.getText().includes(`theirs-${tag}`))
    const editor = await vscode.window.showTextDocument(shared(name), {preview: false})
    assert.ok(await editor.edit((edit) => edit.insert(new vscode.Position(0, 0), `mine-${tag}\n`)))
    await until(`both have the same text (${tag})`, () => theirs(name) === shared(name).getText(), undefined, () => both(name))
}

const sharer = () => Number(fs.readFileSync(path.join(root, "sharer.pid"), "utf8"))
const startSharer = () => fs.writeFileSync(path.join(root, "start-sharer"), "")
const endMark = () => fs.appendFileSync(path.join(root, "results"), "-- window reload\n")

/** Types a line which the daemon, stopped, neither reads nor answers. */
async function typeUnanswered(line) {
    const editor = await open("link", FILE)
    process.kill(sharer(), "SIGSTOP")
    assert.ok(await editor.edit((edit) => edit.insert(new vscode.Position(0, 0), `${line}\n`)))
    await sleep(2000)
}

/** The stopped daemon dies with what it had not read, and another one starts: the line must survive. */
async function stillThere(line) {
    await until("the tab is restored", () => shared(FILE), 30000)
    await sleep(2000)
    process.kill(sharer(), "SIGKILL")
    startSharer()
    const once = () => shared(FILE).getText().split(line).length === 2 && theirs(FILE) === shared(FILE).getText()
    await until("both have the line once", once, 120000, () => both(FILE))
    await inSync(FILE, `after-${line}`)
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
        "others' text around the cursor splits no character": async () => {
            const editor = await open("link", FILE)
            assert.ok(await editor.edit((edit) => edit.insert(new vscode.Position(0, 0), "abcd\n")))
            await until("they have the line", () => theirs(FILE).startsWith("abcd\n"))
            editor.selection = new vscode.Selection(0, 2, 0, 2)
            fs.writeFileSync(path.join(root, "b", FILE), theirs(FILE).replace("abcd", "a\u{1f49a}d"))
            await until("their character arrives", () => editor.document.lineAt(0).text === "a\u{1f49a}d")
            await vscode.commands.executeCommand("type", {text: "Z"})
            const line = () => editor.document.lineAt(0).text
            assert.ok(["aZ\u{1f49a}d", "a\u{1f49a}Zd"].includes(line()), JSON.stringify(line()))
            await until("they have the same", () => theirs(FILE) === editor.document.getText(), undefined, () => both(FILE))
        },
        "undo and redo leave what others typed": async () => {
            const editor = await open("link", FILE)
            const before = editor.document.getText()
            editor.selection = new vscode.Selection(0, 0, 0, 0)
            await vscode.commands.executeCommand("type", {text: "mine"})
            await until("they have my word", () => theirs(FILE) === `mine${before}`)
            theyAdd(FILE, "theirs-before-undo")
            await until("their line arrives", () => editor.document.getText() === `mine${before}theirs-before-undo\n`)
            // VS Code's own undo would take their line back.
            await vscode.commands.executeCommand("teamtypev.undo")
            assert.equal(editor.document.getText(), `${before}theirs-before-undo\n`)
            await until("they keep their line", () => theirs(FILE) === `${before}theirs-before-undo\n`)
            await vscode.commands.executeCommand("teamtypev.redo")
            await until("they have my word again", () => theirs(FILE) === `mine${before}theirs-before-undo\n`)
            await vscode.commands.executeCommand("teamtypev.undo")
            await vscode.commands.executeCommand("teamtypev.undo")
            await until("nothing else is taken back", () => theirs(FILE).endsWith("theirs-before-undo\n"))
            // VS Code's own undo, as from its menu, takes their line back; the next undo returns it.
            theyAdd(FILE, "theirs-before-menu")
            await until("their next line arrives", () => editor.document.getText().endsWith("theirs-before-menu\n"))
            const both = editor.document.getText()
            await vscode.commands.executeCommand("undo")
            await until("they lost their line", () => !theirs(FILE).includes("theirs-before-menu"))
            await vscode.commands.executeCommand("teamtypev.undo")
            await until("they have it again", () => theirs(FILE) === both)
            await inSync(FILE, "after-undo")
        },
        "undo in a CRLF file, after line breaks of the other kind, with brackets and two cursors": async () => {
            fs.writeFileSync(path.join(root, "a", "crlf.txt"), "one\r\ntwo\r\n")
            await until("they have the file", () => fs.existsSync(path.join(root, "b", "crlf.txt")))
            const editor = await open("link", "crlf.txt")
            const text = () => editor.document.getText()
            const type = async (word) => {
                for (const char of word) await vscode.commands.executeCommand("type", {text: char})
                await sleep(300)
            }
            const undo = () => vscode.commands.executeCommand("teamtypev.undo")
            editor.selection = new vscode.Selection(0, 0, 0, 0)
            await type("me")
            theyAdd("crlf.txt", "theirs")
            await until("their line arrives", () => text() === "meone\r\ntwo\r\ntheirs\r\n")
            await sleep(1000)
            await undo()
            assert.equal(text(), "one\r\ntwo\r\ntheirs\r\n")
            editor.selection = new vscode.Selection(2, 6, 2, 6)
            await type("(x)")
            assert.ok(text().endsWith("theirs(x)\r\n"))
            for (let i = 0; i < 3 && text().includes("("); i++) {
                const before = text()
                await undo()
                assert.notEqual(text(), before, "each undo changes something")
            }
            assert.equal(text(), "one\r\ntwo\r\ntheirs\r\n")
            editor.selections = [new vscode.Selection(0, 3, 0, 3), new vscode.Selection(1, 3, 1, 3)]
            await type("hello")
            assert.equal(text(), "onehello\r\ntwohello\r\ntheirs\r\n")
            await undo()
            assert.equal(text(), "one\r\ntwo\r\ntheirs\r\n")
            assert.equal(editor.selections.length, 2)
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
        "an editor that was stopped gets what it missed joined, not as one change after another": async () => {
            await open("link", FILE)
            let nChanges = 0
            const watching = vscode.workspace.onDidChangeTextDocument(
                (event) => event.document === shared(FILE) && event.contentChanges.length && nChanges++,
            )
            // Another process stops this one, types 100 times as a 2nd editor of the daemon, and lets it go on.
            const script = `import json, os, signal, socket, sys, time
def send(**message):
    other.sendall((json.dumps({"jsonrpc": "2.0", **message}) + "\\n").encode())
    if "id" in message:
        assert any(json.loads(line).get("id") == message["id"] for line in answers)
os.kill(int(sys.argv[1]), signal.SIGSTOP)
try:
    other = socket.socket(socket.AF_UNIX)
    other.connect(".teamtypev/socket")
    answers, uri = other.makefile("r"), "file://" + os.path.realpath(sys.argv[2])
    send(id=1, method="open", params={"uri": uri, "content": open(sys.argv[2]).read(), "daemonWrites": True})
    place = {"line": 0, "character": 0}
    delta = [{"range": {"start": place, "end": place}, "replacement": "x"}]
    for i in range(99):
        send(method="edit", params={"uri": uri, "revision": 0, "delta": delta})
    send(id=2, method="edit", params={"uri": uri, "revision": 0, "delta": delta})
    time.sleep(1)
finally:
    os.kill(int(sys.argv[1]), signal.SIGCONT)`
            const typist = spawn("python3", ["-c", script, String(process.pid), FILE], {cwd: path.join(root, "a")})
            assert.equal(await new Promise((resolve) => typist.on("exit", resolve)), 0)
            await until("what was missed", () => shared(FILE).getText().startsWith("x".repeat(100)), 20000)
            watching.dispose()
            assert.ok(nChanges <= 10, `the text changed ${nChanges} times`)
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
    daemonDown: {
        "4: a reload while the daemon is down keeps what was typed, and merges what others typed": async () => {
            await until("the tab is restored", () => shared(FILE))
            const editor = await vscode.window.showTextDocument(shared(FILE), {preview: false})
            assert.ok(await editor.edit((edit) => edit.insert(new vscode.Position(0, 0), "typed-after-reload\n")))
            await sleep(2000)
            startSharer()
            const lines = ["typed-while-down", "typed-after-reload", "theirs-while-down"]
            const once = (text) => lines.every((line) => text.split(line).length === 2)
            await until(
                "both have every line once",
                () => once(shared(FILE).getText()) && theirs(FILE) === shared(FILE).getText(),
                120000,
            )
            await inSync(FILE, "daemon-back")
        },
    },
    reconnecting: {
        "a reload during an unanswered reconnect keeps edits on both sides": async () => {
            await until("the tab is restored", () => shared(FILE), 30000)
            startSharer()
            await until("both edits arrive once", () => {
                const text = shared(FILE).getText()
                return ["mine-during-retry", "theirs-during-retry"].every((line) => text.split(line).length === 2)
                    && text === theirs(FILE)
            }, 120000)
            await inSync(FILE, "retry")
        },
    },
    unanswered: {
        "1: a reload keeps what the daemon never answered": () => stillThere("typed-unanswered"),
    },
    hostKilled: {
        "1: a killed extension host keeps what the daemon never answered": () => stillThere("typed-before-kill"),
    },
}

/** What ends a group of cases: what happens while the window is down, then the reload of the window. */
const between = {
    first: async () => {
        await open("link", FILE)
        theyAdd(FILE, "theirs-before-reload")
        await sleep(1000)
        // What they write while the window is down arrives when the restored tab is joined.
        setTimeout(() => theyAdd(FILE, "theirs-while-away"), 100)
        await sleep(200)
    },
    reloaded: async () => {
        const editor = await open("link", FILE)
        process.kill(sharer(), "SIGTERM")
        await sleep(3000)
        assert.ok(await editor.edit((edit) => edit.insert(new vscode.Position(0, 0), "typed-while-down\n")))
        theyAdd(FILE, "theirs-while-down")
        await sleep(3000)
    },
    daemonDown: async () => {
        const editor = await open("link", FILE)
        process.kill(sharer(), "SIGTERM")
        await sleep(3000)
        const socket = path.join(root, "a", ".teamtypev", "socket")
        fs.rmSync(socket, {force: true})
        let opening
        const server = require("node:net").createServer((client) => {
            const lines = require("node:readline").createInterface({input: client})
            lines.on("line", (line) => {
                const {method, id, params} = JSON.parse(line)
                // What the client asks before `open`.
                const result = {daemonWriter: {namedEdits: 1}, applied: {n: null}}[method]
                if (result) client.write(JSON.stringify({jsonrpc: "2.0", id, result}) + "\n")
                if (method === "open" && path.basename(vscode.Uri.parse(params.uri).path) === FILE) opening = client
            })
        })
        await new Promise((resolve, reject) => server.once("error", reject).listen(socket, resolve))
        try {
            await until("a reconnect reaches open", () => opening?.readyState === "open", 30000)
            const pending = opening
            assert.ok(await editor.edit((edit) => edit.insert(new vscode.Position(0, 0), "mine-during-retry\n")))
            theyAdd(FILE, "theirs-during-retry")
            await sleep(1500)
            assert.equal(pending.readyState, "open", "the reconnect must still be waiting at reload")
        } finally {
            server.close()
        }
    },
    reconnecting: () => typeUnanswered("typed-unanswered"),
    // VS Code starts another extension host in the same window; nothing is deactivated.
    unanswered: async () => {
        await typeUnanswered("typed-before-kill")
        endMark()
        process.kill(process.pid, "SIGKILL")
        await sleep(30000)
    },
}

/** Runs once in each window, which the results file tells apart. */
exports.run = async () => {
    const results = path.join(root, "results")
    const done = fs.existsSync(results) ? fs.readFileSync(results, "utf8").split("-- window reload\n").length - 1 : 0
    const session = Object.keys(cases)[done]
    for (const [name, run] of Object.entries(cases[session])) {
        try {
            await run()
            fs.appendFileSync(results, `ok    ${name}\n`)
        } catch (error) {
            fs.appendFileSync(results, `FAIL  ${name}: ${String(error.message).split("\n")[0]}\n`)
        }
    }
    if (between[session]) {
        await between[session]().catch((error) => fs.appendFileSync(results, `FAIL  before a reload: ${error.message}\n`))
        endMark()
        await vscode.commands.executeCommand("workbench.action.reloadWindow")
    } else {
        fs.appendFileSync(results, "end\n")
        await vscode.commands.executeCommand("workbench.action.quit")
    }
}
