// SPDX-FileCopyrightText: 2026 Sichang He
//
// SPDX-License-Identifier: AGPL-3.0-or-later

// The built plugin (`npm run compile` first) with a real daemon and real `teamtypev client --session`,
// against fake_vscode.cjs. 2 people: each a plugin of its own, on 1 daemon.
// Needs TEAMTYPEV_BIN, else skips. ONLY=substring runs some cases; SEEDS (default 6) random ones.
const assert = require("node:assert/strict")
const cp = require("node:child_process")
const fs = require("node:fs")
const os = require("node:os")
const path = require("node:path")
const {Host, Renderer, Uri, Position, Range, Selection, TextEdit, clientsOf} = require("./fake_vscode.cjs")

const bin = process.env.TEAMTYPEV_BIN
if (!bin) {
    console.log("session: skipped, set TEAMTYPEV_BIN")
    process.exit(0)
}
const root = fs.realpathSync(fs.mkdtempSync(path.join(os.tmpdir(), "ttv-vs-")))
process.env.HOME = root
// A write to a client that just ended: `vscode-jsonrpc` rejects a second promise that nothing holds, which
// VS Code only logs.
process.on("unhandledRejection", (error) => {
    if (!["ERR_STREAM_DESTROYED", "ERR_STREAM_WRITE_AFTER_END", "EPIPE"].includes(error.code)) throw error
})

const sleep = (ms) => new Promise((resolve) => setTimeout(resolve, ms))
async function until(what, check, ms = 20000) {
    const end = Date.now() + ms
    while (!check()) {
        if (Date.now() > end) throw new Error(`no ${what}`)
        await sleep(20)
    }
}

const made = []

/** A project with its daemon. */
class Folder {
    constructor(name, files = {"a.txt": "alpha\n"}) {
        this.path = path.join(root, name)
        fs.mkdirSync(path.join(this.path, ".teamtypev"), {recursive: true, mode: 0o700})
        for (const [file, text] of Object.entries(files)) fs.writeFileSync(this.file(file), text)
        this.hosts = []
        made.push(this)
    }
    file(name = "a.txt") {
        return path.join(this.path, name)
    }
    read(name) {
        return fs.readFileSync(this.file(name), "utf8")
    }
    async up() {
        const socket = path.join(this.path, ".teamtypev", "socket")
        fs.rmSync(socket, {force: true})
        this.daemon = cp.spawn(bin, ["share", "--no-join-code"], {cwd: this.path, stdio: "ignore"})
        await until("daemon", () => fs.existsSync(socket))
    }
    async down() {
        const exited = new Promise((resolve) => this.daemon.once("exit", resolve))
        this.daemon.kill("SIGKILL")
        await exited
    }
    person(renderer = new Renderer()) {
        const host = new Host(renderer, this.path, [bin, "client"])
        this.hosts.push(host)
        return host
    }
    copies() {
        const trash = path.join(this.path, ".teamtypev", "trash")
        return fs.existsSync(trash)
            ? fs.readdirSync(trash).map((f) => fs.readFileSync(path.join(trash, f), "utf8"))
            : []
    }
    async end() {
        for (const host of this.hosts) if (host.renderer.host === host) await host.stop()
        if (this.daemon && this.daemon.exitCode === null && this.daemon.signalCode === null) await this.down()
    }
}

/** 2 people who share `a.txt`. */
async function two(name, files) {
    const folder = new Folder(name, files)
    await folder.up()
    const [me, other] = [folder.person(), folder.person()]
    const [mine, theirs] = [await me.share(folder.file()), await other.share(folder.file())]
    return {folder, me, other, mine, theirs}
}

const count = (text, part) => text.split(part).length - 1
async function agree(what, folder, documents, parts = []) {
    const texts = () => [folder.read("a.txt"), ...documents.map((d) => d.getText())]
    const same = () => texts().every((t) => t === texts()[0]) && parts.every((p) => count(texts()[0], p) === 1)
    await until(what, same).catch((error) => {
        const wrong = parts.filter((p) => count(texts()[0], p) !== 1).map((p) => `${p} ${count(texts()[0], p)}`)
        const n = new Set(texts()).size
        throw new Error(`${error.message}: ${n} texts; times there: ${wrong}; ${JSON.stringify(n > 1 ? texts() : texts()[0])}`)
    })
}
const silent = (host) => assert.deepEqual([host.errors, host.warnings, host.infos], [[], [], []])

const cases = {
    async "typing and others' text, both ways, as 1 file"() {
        const {folder, me, other, mine, theirs} = await two("both")
        mine.type(0, "mine\n")
        theirs.type(theirs.getText().length, "theirs\n")
        await agree("both", folder, [mine, theirs], ["mine", "theirs"])
        // The plugin saves nothing by itself: a save runs the save participants on text being typed.
        assert.equal(mine.isDirty, true)
        assert.ok(await mine.save())
        assert.equal(mine.isDirty, false)
        silent(me)
        silent(other)
    },
    async "astral characters, CRLF, several cursors and a half of a surrogate pair"() {
        const {folder, mine, theirs} = await two("crlf", {"a.txt": "a😀\r\nbb\r\n\r\ncc\r\n"})
        mine.edit([1, 2, 3].map((line) => new TextEdit(new Range(line, 0, line, 0), "🐟;")))
        theirs.type(1, "é")
        await agree("crlf", folder, [mine, theirs], ["é"])
        assert.equal(count(folder.read("a.txt"), "🐟;"), 3)
        assert.equal(count(folder.read("a.txt"), "\n"), count(folder.read("a.txt"), "\r\n"))
        mine.type(mine.getText().indexOf("😀"), "", 1)
        await until("half", () => folder.read("a.txt").includes("\ufffd"))
    },
    async "a BOM stays in the file and out of the tab"() {
        const {folder, mine, theirs} = await two("bom", {"a.txt": "\ufeffone\ntwo\n"})
        assert.equal(mine.getText(), "one\ntwo\n")
        mine.type(0, "X")
        await until("typed", () => folder.read("a.txt") === "\ufeffXone\ntwo\n" && theirs.getText() === "Xone\ntwo\n")
        theirs.type(0, "Y")
        await until("patched", () => mine.getText() === "YXone\ntwo\n")
        await until("file", () => folder.read("a.txt") === "\ufeffYXone\ntwo\n")
        assert.ok(await mine.save())
        assert.equal(folder.read("a.txt"), "\ufeffYXone\ntwo\n")
    },
    async "typing while others' text is applied: the edit is refused and comes again"() {
        const {folder, me, mine, theirs} = await two("refused")
        let n = 0
        me.beforeApply = async () => {
            if (n < 8) mine.type(0, `m${n++};`)
        }
        for (let i = 0; i < 8; i++) {
            theirs.type(theirs.getText().length, `t${i};`)
            await sleep(60)
        }
        const parts = [...Array(8).keys()].flatMap((i) => [`m${i};`, `t${i};`])
        await agree("refused", folder, [mine, theirs], parts)
        silent(me)
    },
    async "a local edit identical to the one being applied"() {
        const {folder, me, mine, theirs} = await two("identical")
        let done = false
        me.beforeApply = async () => {
            if (!done) mine.type(0, "x")
            done = true
        }
        theirs.type(0, "x")
        await until("both", () => count(folder.read("a.txt"), "x") === 2)
        await agree("identical", folder, [mine, theirs])
        assert.equal(count(mine.getText(), "x"), 2)
    },
    async "a change that VS Code never applies ends the sharing, and Save keeps what others wrote"() {
        const {folder, me, mine, theirs} = await two("never")
        // VS Code refuses, or throws.
        let n = 0
        me.vscode.workspace.applyEdit = async () => {
            if (n++ % 2) throw new Error("no edit")
            return false
        }
        theirs.type(0, "theirs\n")
        await until("stopped", () => me.warnings.some((w) => w.includes("cannot apply what others changed")), 30000)
        mine.type(0, "mine\n")
        assert.equal(await mine.save(), false)
        assert.match(me.errors.join(), /changed on disk/)
        assert.equal(folder.read("a.txt"), "theirs\nalpha\n")
    },
    async "the daemon is killed and started again while both type"() {
        const {folder, me, mine, theirs} = await two("daemon")
        const parts = []
        for (let i = 0; i < 12; i++) {
            mine.type(0, `m${i};`)
            theirs.type(theirs.getText().length, `t${i};`)
            parts.push(`m${i};`, `t${i};`)
            if (i === 3) await folder.down()
            if (i === 8) await folder.up()
            await sleep(40)
        }
        await agree("daemon", folder, [mine, theirs], parts)
        // A restart is no news.
        silent(me)
    },
    async "what both type alike while the daemon is down is there from each, and what both had once"() {
        const {folder, me, mine, theirs} = await two("alike")
        mine.type(0, "had;")
        await until("shared", () => theirs.getText().includes("had;"))
        await folder.down()
        mine.type(0, "same;")
        theirs.type(0, "same;")
        await sleep(300)
        await folder.up()
        await until("both", () => count(folder.read("a.txt"), "same;") === 2)
        await agree("alike", folder, [mine, theirs], ["had;"])
        assert.equal(count(mine.getText(), "same;"), 2)
        silent(me)
    },
    async "the client is killed while both type: no message, and nothing doubled"() {
        const {folder, me, mine, theirs} = await two("client")
        const parts = []
        for (let i = 0; i < 12; i++) {
            mine.type(0, `m${i};`)
            theirs.type(theirs.getText().length, `t${i};`)
            parts.push(`m${i};`, `t${i};`)
            if (i % 4 === 2) {
                const clients = clientsOf(process.pid, folder.path)
                process.kill(clients[0], "SIGKILL")
            }
            await sleep(150)
        }
        await agree("client", folder, [mine, theirs], parts)
        await sleep(3500)
        silent(me)
        assert.deepEqual(folder.copies(), [])
    },
    async "no daemon is said once, only when it lasts, and not again for a restart"() {
        const {folder, me} = await two("down")
        await folder.down()
        await sleep(1000)
        silent(me)
        await until("said", () => me.errors.length, 10000)
        await sleep(1000)
        assert.equal(me.errors.length, 1)
        assert.match(me.errors[0], /not running/)
        assert.match(me.status.at(-1), /not running/)
        await folder.up()
        await until("up", () => !me.status.at(-1).includes("not running"))
    },
    async "a save while the daemon hangs fails and says so, and the next one waits 1 s"() {
        const {folder, me, mine} = await two("hung")
        folder.daemon.kill("SIGSTOP")
        mine.type(0, "typed\n")
        let start = Date.now()
        assert.equal(await mine.save(), false)
        assert.ok(Date.now() - start < 20000)
        assert.match(me.errors.join(), /not saved: the TeamTypeV daemon does not answer/)
        assert.equal(mine.isDirty, true)
        start = Date.now()
        assert.equal(await mine.save(), false)
        assert.ok(Date.now() - start < 3000, "the second save waited long")
        folder.daemon.kill("SIGCONT")
        await until("saved", () => folder.read("a.txt") === "typed\nalpha\n")
        assert.ok(await mine.save())
    },
    async "a save whose client hangs replaces it"() {
        const {folder, me, mine} = await two("hung-client")
        const [pid] = clientsOf(process.pid, folder.path)
        process.kill(pid, "SIGSTOP")
        mine.type(0, "typed\n")
        assert.ok(await mine.save(), me.errors.join())
        assert.equal(folder.read("a.txt"), "typed\nalpha\n")
        assert.ok(!clientsOf(process.pid, folder.path).includes(pid))
    },
    async "others' text waits while a save formats, and for not more than 5 s"() {
        const {folder, me, mine, theirs} = await two("participants", {"a.txt": "alpha  \n"})
        let format
        me.participants = () => new Promise((resolve) => (format = resolve))
        mine.type(0, "m\n")
        await until("sent", () => theirs.getText().startsWith("m"))
        const saved = mine.save()
        theirs.type(0, "theirs\n")
        await sleep(500)
        assert.ok(!mine.getText().includes("theirs"), "applied while the formatter ran")
        const spaces = mine.getText().indexOf("  \n")
        mine.type(spaces, "", 2)
        format()
        assert.ok(await saved)
        await agree("formatted", folder, [mine, theirs], ["theirs", "alpha\n"])
        // A participant that cancels, or a person: `writeFile` never comes.
        me.fire("willSave", {document: mine})
        theirs.type(0, "later\n")
        await sleep(1000)
        assert.ok(!mine.getText().includes("later"))
        // What is typed meanwhile makes the held text stale: its positions are not those of the tab now.
        theirs.type(theirs.getText().length, "last\n")
        // Nothing of the plugin runs meanwhile, so it types before it reads what the client has sent.
        await new Promise((resolve) => setImmediate(resolve))
        Atomics.wait(new Int32Array(new SharedArrayBuffer(4)), 0, 0, 1000)
        me.fire("willSave", {document: mine})
        mine.type(0, "during\n")
        await until("released", () => mine.getText().includes("later"), 6000)
        await agree("stale", folder, [mine, theirs], ["during", "later\n", "last\n", "theirs\n", "alpha\n"])
    },
    async "another's cursor is where it is also if it came before their text was in"() {
        const {me, mine, other, theirs} = await two("cursor")
        const typeWithCursor = async (text) => {
            theirs.type(theirs.getText().length, text)
            const end = theirs.positionAt(theirs.getText().length)
            await sleep(100)
            other.fire("selection", {textEditor: {document: theirs}, selections: [new Selection(end, end)]})
        }
        const placed = () => mine.getText() === theirs.getText() && mine.cursors?.[0] === mine.getText().length
        // VS Code takes a while to apply their line: the cursor message comes meanwhile.
        me.beforeApply = () => sleep(500)
        await typeWithCursor("one\n")
        await until("placed after a slow edit", placed, 5000)
        // Their line waits for the save participants.
        me.beforeApply = async () => {}
        me.fire("willSave", {document: mine})
        await typeWithCursor("two\n")
        await until("placed after a save", placed, 8000)
    },
    async "a reload brings unsaved text back once, with no copy"() {

        const {folder, me, mine, theirs} = await two("reload")
        folder.daemon.kill("SIGSTOP")
        mine.type(0, "unsaved\n")
        await sleep(300)
        await me.stop()
        const next = folder.person(me.renderer)
        folder.daemon.kill("SIGCONT")
        await agree("reload", folder, [mine, theirs], ["unsaved"])
        mine.type(0, "after\n")
        await agree("after", folder, [mine, theirs], ["unsaved", "after"])
        assert.deepEqual(folder.copies(), [])
        silent(next)
    },
    async "a reload leaves no journal that no unsaved text needs"() {
        const {folder, me} = await two("journals")
        const journals = () => fs.readdirSync(path.join(folder.path, ".teamtypev/tabs")).length
        const before = journals()
        for (let i = 0, host = me; i < 3; i++) {
            await host.stop()
            host = folder.person(me.renderer)
            await sleep(1000)
        }
        assert.equal(journals(), before)
    },
    async "what VS Code had not backed up when it was killed still arrives, or is kept and said"() {
        const folder = new Folder("unbacked")
        await folder.up()
        const me = folder.person()
        const pid = Object.getOwnPropertyDescriptor(process, "pid")
        Object.defineProperty(process, "pid", {...pid, value: 2 ** 30})
        const mine = await me.share(folder.file())
        Object.defineProperty(process, "pid", pid)
        await folder.down()
        mine.type(0, "typed\n")
        await sleep(300)
        await me.stop(false)
        me.renderer.documents = []
        const next = folder.person(me.renderer)
        await next.share(folder.file())
        await folder.up()
        const isThere = () => folder.read("a.txt").includes("typed")
        await until("there", () => isThere() || folder.copies().some((copy) => copy.includes("typed")))
    },
    async "after VS Code was killed, a tab that it shows only later is still merged"() {
        const folder = new Folder("later", {"a.txt": "alpha\n", "b.txt": "beta\n"})
        await folder.up()
        const me = folder.person()
        // The journals name an editor that no longer runs.
        const pid = Object.getOwnPropertyDescriptor(process, "pid")
        Object.defineProperty(process, "pid", {...pid, value: 2 ** 30})
        const [first, second] = [await me.share(folder.file()), await me.share(folder.file("b.txt"))]
        Object.defineProperty(process, "pid", pid)
        folder.daemon.kill("SIGSTOP")
        first.type(0, "one\n")
        second.type(0, "two\n")
        await sleep(300)
        await me.stop(false)
        me.renderer.documents = me.renderer.documents.filter((d) => d !== second)
        const next = folder.person(me.renderer)
        await sleep(1000)
        me.renderer.documents.push(second)
        next.fire("open", second)
        folder.daemon.kill("SIGCONT")
        await until("both", () => folder.read("b.txt") === "two\nbeta\n" && second.getText() === "two\nbeta\n")
        await agree("later", folder, [first], ["one"])
        await sleep(1000)
        assert.deepEqual([folder.copies(), next.warnings], [[], []])
    },
    async "a text that VS Code brings back before it says it is unsaved is still merged"() {
        const {folder, me, mine, theirs} = await two("brought")
        folder.daemon.kill("SIGSTOP")
        // The daemon gets 1 edit at a time: the 2nd waits in the journal.
        mine.type(0, "first\n")
        await sleep(100)
        mine.type(0, "unsaved\n")
        await sleep(300)
        await me.stop()
        await folder.down()
        await folder.up()
        theirs.type(theirs.getText().length, "meanwhile\n")
        await until("theirs written", () => folder.read("a.txt").includes("meanwhile"))
        mine.isDirty = false
        const next = folder.person(me.renderer)
        await agree("brought", folder, [mine, theirs], ["first", "unsaved", "meanwhile"])
        assert.deepEqual(folder.copies(), [])
        silent(next)
    },
    async "a window closed and opened again gets what others typed meanwhile, with no copy"() {
        const {folder, me, mine, theirs} = await two("quit")
        mine.type(0, "unsaved\n")
        await until("sent", () => theirs.getText().includes("unsaved"))
        await me.stop()
        theirs.type(theirs.getText().length, "meanwhile\n")
        await sleep(300)
        const next = folder.person(me.renderer)
        await agree("quit", folder, [mine, theirs], ["unsaved", "meanwhile"])
        assert.deepEqual(folder.copies(), [])
        silent(next)
    },
    async "a restored text that nothing explains is kept as a copy and said"() {
        const {folder, me, mine, theirs} = await two("copy")
        await me.stop(false)
        // Typed while no host was there to hear it.
        mine.type(0, "lost?\n")
        const next = folder.person(me.renderer)
        await until("copied", () => next.warnings.length)
        assert.match(next.warnings[0], /your version is in .*trash/i)
        assert.deepEqual(folder.copies(), ["lost?\nalpha\n"])
        await agree("shared text", folder, [mine, theirs])
        assert.equal(mine.getText(), "alpha\n")
    },
    async "without a daemon a file opens, types, saves and closes"() {
        const folder = new Folder("offline")
        const me = folder.person()
        const mine = await me.share(folder.file())
        mine.type(0, "one\n")
        assert.ok(await mine.save())
        assert.equal(folder.read("a.txt"), "one\nalpha\n")
        mine.type(0, "two\n")
        assert.ok(await mine.save())
        assert.equal(folder.read("a.txt"), "two\none\nalpha\n")
        me.close(mine)
        await folder.up()
        const other = folder.person()
        const theirs = await other.share(folder.file())
        await sleep(1000)
        assert.equal(theirs.getText(), "two\none\nalpha\n")
    },
    async "typed before a daemon ran, and saved after it came"() {
        const folder = new Folder("late")
        const me = folder.person()
        const mine = await me.share(folder.file())
        mine.type(0, "early\n")
        await folder.up()
        await sleep(2000)
        mine.type(0, "late\n")
        assert.ok(await mine.save(), me.errors.join())
        await agree("late", folder, [mine], ["early", "late"])
    },
    async "Don't Save without a daemon throws the text away, opened without one"() {
        const folder = new Folder("discard")
        const me = folder.person()
        const mine = await me.share(folder.file())
        mine.type(0, "thrown\n")
        await sleep(300)
        me.discard(mine)
        await folder.up()
        await sleep(2000)
        assert.equal(folder.read("a.txt"), "alpha\n")
        assert.deepEqual(folder.copies(), [])
    },
    async "Don't Save without a daemon throws the text away, after the daemon was killed"() {
        const {folder, me, other, mine, theirs} = await two("discard-killed")
        other.close(theirs)
        await folder.down()
        mine.type(0, "thrown\n")
        await sleep(300)
        me.discard(mine)
        await folder.up()
        await sleep(2000)
        assert.equal(folder.read("a.txt"), "alpha\n")
        const again = await me.share(folder.file())
        assert.equal(again.getText(), "alpha\n")
        assert.deepEqual(folder.copies(), [])
    },
    async "a change of language mode without a daemon keeps the text"() {
        const folder = new Folder("language")
        const me = folder.person()
        const mine = await me.share(folder.file())
        mine.type(0, "kept\n")
        await sleep(300)
        const next = me.changeLanguage(mine)
        next.type(0, "more\n")
        await sleep(300)
        await folder.up()
        await agree("language", folder, [next], ["kept", "more"])
        assert.deepEqual(folder.copies(), [])
        silent(me)
    },
    async "typed without a daemon stays in the tab through a reload"() {
        const folder = new Folder("offline-reload")
        const me = folder.person()
        const mine = await me.share(folder.file())
        mine.type(0, "one\n")
        await sleep(300)
        await me.stop()
        const next = folder.person(me.renderer)
        await sleep(1000)
        await folder.up()
        await agree("offline reload", folder, [mine], ["one", "alpha"])
        assert.deepEqual(folder.copies(), [])
        assert.deepEqual(next.warnings, [])
    },
    async "a rename whose save is refused leaves the tab open with its text"() {
        const folder = new Folder("refused-rename")
        const me = folder.person()
        const mine = await me.share(folder.file())
        mine.type(0, "typed\n")
        await sleep(300)
        fs.writeFileSync(folder.file(), "outside\n")
        await rename(me, folder)
        assertKept(me, mine, "typed\nalpha\n")
    },
    async "a rename while the daemon hangs leaves the tab open with its text"() {
        const {folder, me, mine} = await two("hung-rename")
        folder.daemon.kill("SIGSTOP")
        mine.type(0, "typed\n")
        await rename(me, folder)
        folder.daemon.kill("SIGCONT")
        assertKept(me, mine, "typed\nalpha\n")
    },
    async "a save that outlasts the rename leaves the tab open"() {
        const {folder, me, mine} = await two("slow-rename")
        folder.daemon.kill("SIGSTOP")
        mine.type(0, "typed\n")
        // VS Code no longer waits: the file moves, and the save succeeds after.
        await rename(me, folder, () => folder.daemon.kill("SIGCONT"))
        assertKept(me, mine, "typed\nalpha\n")
    },
    async "a revert without a daemon can be undone after more typing"() {
        const folder = new Folder("revert-undo")
        const me = folder.person()
        const mine = await me.share(folder.file())
        mine.type(0, "a long line of typing\n")
        await sleep(300)
        me.discard(mine)
        await sleep(300)
        mine.type(0, "new;")
        await sleep(300)
        await me.vscode.window.showTextDocument(mine)
        await me.commands["teamtypev.undo"]()
        assert.equal(mine.getText(), "alpha\n")
    },
    async "a revert after another program wrote the file adds nothing to it"() {
        const folder = new Folder("revert-outside")
        const me = folder.person()
        await folder.up()
        me.close(await me.share(folder.file()))
        await sleep(500)
        await folder.down()
        const mine = await me.share(folder.file())
        mine.type(0, "typed\n")
        await sleep(300)
        fs.writeFileSync(folder.file(), "alpha\noutside\n")
        me.discard(mine)
        await sleep(300)
        await folder.up()
        await sleep(2500)
        assert.deepEqual([folder.read("a.txt"), mine.getText()], ["alpha\noutside\n", "alpha\noutside\n"])
    },
    async "a save that cannot write the file keeps the journal"() {
        const folder = new Folder("unwritable")
        const me = folder.person()
        const mine = await me.share(folder.file())
        mine.type(0, "typed\n")
        await sleep(300)
        fs.chmodSync(folder.file(), 0o444)
        assert.equal(await mine.save(), false)
        fs.chmodSync(folder.file(), 0o644)
        await folder.up()
        await until("shared", () => folder.read("a.txt") === "typed\nalpha\n")
    },
    async "others' text that comes between the save and the close of a rename"() {
        const {folder, me, mine, theirs} = await two("rename-others")
        mine.type(0, "mine\n")
        await until("sent", () => theirs.getText().startsWith("mine"))
        // One of theirs is on its way into the tab when the rename starts, and one comes after the save.
        me.beforeApply = () => sleep(600)
        theirs.type(0, "early\n")
        await sleep(200)
        me.beforeClose = async () => {
            theirs.type(0, "theirs\n")
            await sleep(900)
        }
        await rename(me, folder)
        assert.ok(!me.renderer.documents.includes(mine), "not closed")
        assert.deepEqual(me.warnings, [])
        await until("shared", () => sharedTab(me, folder.file("b.txt"))?.getText().includes("mine"))
    },
    async "a close that the person cancels leaves the tab shared"() {
        const {folder, me, mine} = await two("rename-cancel")
        me.vscode.window.tabGroups.close = async () => false
        await rename(me, folder)
        assert.ok(me.renderer.documents.includes(mine))
        assert.match(me.warnings.join(), /stays open.*b\.txt has its text/)
        mine.type(0, "later\n")
        assert.ok(await mine.save(), me.errors.join())
        assert.equal(folder.read("a.txt"), "later\nalpha\n")
    },
    async "a rename that fails leaves a shared tab, and its target is an ordinary new file"() {
        const {folder, me, mine, theirs} = await two("rename-failed")
        mine.type(0, "mine\n")
        // VS Code says nothing of a rename that fails.
        let waited
        const files = [{oldUri: Uri.file(folder.file()), newUri: Uri.file(folder.file("b.txt"))}]
        me.fire("willRename", {files, waitUntil: (promise) => (waited = promise)})
        await waited
        assert.ok(!me.renderer.documents.includes(mine))
        const again = () => sharedTab(me, folder.file())
        await until("open again", again, 10000)
        await sleep(500)
        again().type(0, "after;")
        await until("sent", () => theirs.getText() === "after;mine\nalpha\n")
        fs.writeFileSync(folder.file("b.txt"), "new\n")
        const later = await me.share(folder.file("b.txt"))
        later.type(0, "typed;")
        await until("shared", () => folder.read("b.txt") === "typed;new\n")
    },
    async "a rename slower than the wait for it ends with the new tab alone"() {
        const {folder, me, mine, theirs} = await two("rename-slow")
        mine.type(0, "mine\n")
        const [oldUri, newUri] = [Uri.file(folder.file()), Uri.file(folder.file("b.txt"))]
        let waited
        me.fire("willRename", {files: [{oldUri, newUri}], waitUntil: (promise) => (waited = promise)})
        await waited
        await until("open again", () => sharedTab(me, folder.file()), 10000)
        await sleep(500)
        fs.renameSync(oldUri.fsPath, newUri.fsPath)
        await me.open(newUri)
        me.fire("didRename", {files: [{oldUri, newUri}]})
        await until("new tab", () => sharedTab(me, folder.file("b.txt")))
        await sleep(2000)
        assert.equal(sharedTab(me, folder.file()), undefined)
        assert.ok(!fs.existsSync(oldUri.fsPath), "the old file is back")
        assert.deepEqual([me.errors, me.warnings], [[], []])
        sharedTab(me, folder.file("b.txt")).type(0, "after;")
        await until("shared", () => folder.read("b.txt") === "after;mine\nalpha\n")
    },
    async "a save in the dialog of a close, answered after the rename, is told"() {
        const {folder, me, mine} = await two("rename-late-save")
        const [oldUri, newUri] = [Uri.file(folder.file()), Uri.file(folder.file("b.txt"))]
        me.beforeClose = async () => {
            me.beforeClose = async () => {}
            mine.type(0, "late;")
            fs.renameSync(oldUri.fsPath, newUri.fsPath)
            me.fire("didRename", {files: [{oldUri, newUri}]})
            assert.ok(await mine.save(), me.errors.join())
        }
        let waited
        me.fire("willRename", {files: [{oldUri, newUri}], waitUntil: (promise) => (waited = promise)})
        await waited
        assert.match(me.warnings.join(), /a\.txt was written again/)
        assert.equal(folder.read("a.txt"), "late;alpha\n")
    },
    async "a close that throws leaves others' text coming in"() {
        const {folder, me, mine, theirs} = await two("rename-throws")
        me.vscode.window.tabGroups.close = async () => {
            throw new Error("closing failed")
        }
        await assert.rejects(rename(me, folder), /closing failed/)
        theirs.type(0, "theirs;")
        await until("applied", () => mine.getText().startsWith("theirs;"))
    },
    async "a save of another text than the client has is tried again"() {
        const {folder, me, mine} = await two("differ")
        // No change event: the client does not have this.
        Object.assign(mine, {text: "unreported\nalpha\n", isDirty: true})
        assert.ok(await mine.save(), me.errors.join())
        assert.equal(folder.read("a.txt"), "unreported\nalpha\n")
    },
    async "an apply that fails with the patch in the text does not double it"() {
        const {folder, me, mine, theirs} = await two("apply-throws")
        me.afterApply = async () => {
            me.afterApply = undefined
            throw new Error("fails after the text")
        }
        theirs.type(0, "theirs;")
        await sleep(1000)
        theirs.type(0, "after;")
        await agree("apply-throws", folder, [mine, theirs], ["theirs", "after", "alpha"])
    },
    async "every shared file of a renamed folder is shared again"() {
        const names = [0, 1, 2, 3].map((i) => `d/f${i}`)
        const folder = new Folder("dir-rename", {"a.txt": "alpha\n"})
        fs.mkdirSync(folder.file("d"))
        for (const name of names) fs.writeFileSync(folder.file(name), "base\n")
        await folder.up()
        const me = folder.person()
        const documents = []
        for (const name of names) documents.push(await me.share(folder.file(name)))
        documents.forEach((document, i) => document.type(0, `m${i};`))
        assert.ok(await documents[3].save())
        await rename(me, folder, undefined, ["d", "e"])
        const renamed = (i) => sharedTab(me, folder.file(`e/f${i}`))
        await until("all", () => names.every((_, i) => renamed(i)?.getText() === `m${i};base\n`))
        await sleep(500)
        assert.deepEqual(
            me.renderer.documents.filter((d) => d.uri.scheme === "file" && d.fileName.includes("/e/")).length,
            0,
        )
        assert.deepEqual(me.errors, [])
        assert.deepEqual(me.warnings, [])
        const other = folder.person()
        for (let i = 0; i < 4; i++) {
            renamed(i).type(0, "after;")
            const theirs = await other.share(folder.file(`e/f${i}`))
            await until(`shared e/f${i}`, () => theirs.getText() === `after;m${i};base\n`)
        }
    },
    async "a clean tab in a rename that VS Code no longer waits for is closed without a word"() {
        const {folder, me, mine} = await two("late-clean", {"a.txt": "alpha\n", "c.txt": "c\n"})
        const clean = await me.share(folder.file("c.txt"))
        folder.daemon.kill("SIGSTOP")
        mine.type(0, "typed\n")
        const files = [
            [folder.file(), folder.file("b.txt")],
            [folder.file("c.txt"), folder.file("d.txt")],
        ].map(([from, to]) => ({oldUri: Uri.file(from), newUri: Uri.file(to)}))
        let waited
        me.fire("willRename", {files, waitUntil: (promise) => (waited = promise)})
        for (const {oldUri, newUri} of files) fs.renameSync(oldUri.fsPath, newUri.fsPath)
        me.fire("didRename", {files})
        await waited
        folder.daemon.kill("SIGCONT")
        assert.ok(!me.renderer.documents.includes(clean), "the clean one stays")
        assert.ok(me.renderer.documents.includes(mine), "the unsaved one is closed")
        assert.doesNotMatch(me.warnings.join(), /c\.txt/)
        await until("opened", () => sharedTab(me, folder.file("d.txt")))
    },
    async "a clean native tab is closed without the command that takes the editor in front"() {
        const {folder, me, mine} = await two("native", {"a.txt": "alpha\n", "c.txt": "c\n"})
        // The person is in another tab by the time the command runs.
        me.vscode.commands.executeCommand = async (name) => {
            if (name === "workbench.action.revertAndCloseActiveEditor") me.close(mine)
        }
        await me.share(folder.file("c.txt"))
        assert.ok(me.renderer.documents.includes(mine))
    },
    async "a shared tab appears only once the daemon has it"() {
        const folder = new Folder("appears")
        await folder.up()
        const me = folder.person()
        folder.daemon.kill("SIGSTOP")
        const shared = me.share(folder.file())
        await sleep(1000)
        assert.ok(!me.renderer.documents.some((d) => d.uri.scheme === "teamtypev"))
        folder.daemon.kill("SIGCONT")
        await shared
    },
    async "an ignored file is an ordinary one, and Save writes it"() {
        const folder = new Folder("ignored", {"a.txt": "alpha\n", ".ignore": "a.txt\n"})
        await folder.up()
        const me = folder.person()
        const mine = await me.share(folder.file())
        await until("said", () => me.infos.length)
        assert.match(me.infos[0], /is not shared/)
        mine.type(0, "typed\n")
        assert.ok(await mine.save(), me.errors.join())
        assert.equal(folder.read("a.txt"), "typed\nalpha\n")
    },
    async "a renamed file gets a tab of its new name"() {
        const {folder, me, mine} = await two("rename")
        mine.type(0, "unsaved\n")
        const [oldUri, newUri] = [Uri.file(folder.file()), Uri.file(folder.file("b.txt"))]
        let waited
        me.fire("willRename", {files: [{oldUri, newUri}], waitUntil: (promise) => (waited = promise)})
        await waited
        assert.equal(folder.read("a.txt"), "unsaved\nalpha\n")
        fs.renameSync(oldUri.fsPath, newUri.fsPath)
        me.fire("didRename", {files: [{oldUri, newUri}]})
        await until("closed", () => !me.renderer.documents.includes(mine))
        const renamed = () => me.renderer.documents.find((d) => d.uri.scheme === "teamtypev")
        await until("new tab", () => renamed()?.fileName === newUri.fsPath)
        assert.equal(renamed().getText(), "unsaved\nalpha\n")
    },
    async "a tab closed and opened again is told nothing of the old one"() {
        const {folder, me, mine, theirs} = await two("reopen")
        for (let i = 0; i < 5; i++) theirs.type(0, `t${i};`)
        me.close(mine)
        const again = await me.open(mine.uri)
        theirs.type(0, "after;")
        await agree("reopen", folder, [again, theirs], ["t0;", "t4;", "after;"])
        silent(me)
    },
    async "a path with a symlink and characters that VS Code encodes"() {
        const folder = new Folder("uri (1) [é]#%", {"a.txt": "alpha\n", "x y@'.txt": "b\n"})
        const link = path.join(root, "link")
        fs.symlinkSync(folder.path, link)
        await folder.up()
        const [me, other] = [folder.person(), folder.person()]
        const mine = await me.share(path.join(link, "x y@'.txt"))
        const theirs = await other.share(folder.file("x y@'.txt"))
        mine.type(0, "mine\n")
        theirs.type(theirs.getText().length, "theirs\n")
        await until("same", () => mine.getText() === "mine\nb\ntheirs\n" && theirs.getText() === mine.getText()).catch(
            () =>
                assert.fail(
                    JSON.stringify([
                        mine.getText(),
                        theirs.getText(),
                        me.infos,
                        me.warnings,
                        me.errors,
                        mine.uri.fsPath,
                    ]),
                ),
        )
    },
    async "a write to the file by another program reaches both tabs"() {
        const {folder, mine, theirs} = await two("outside")
        mine.type(0, "mine\n")
        await until("saved", () => folder.read("a.txt").startsWith("mine"))
        fs.writeFileSync(folder.file(), folder.read("a.txt") + "outside\n")
        await agree("outside", folder, [mine, theirs], ["mine", "outside"])
    },
    async "a program that cannot be run is said, and the file stays an ordinary one to write"() {
        const folder = new Folder("missing")
        const me = new Host(new Renderer(), folder.path, [path.join(root, "nothing"), "client"])
        const mine = await me.share(folder.file())
        await until("said", () => me.errors.some((e) => e.includes("could not run its program")))
        mine.type(0, "typed\n")
        assert.ok(await mine.save(), me.errors.join())
        assert.equal(folder.read("a.txt"), "typed\nalpha\n")
    },
    async "a client that keeps ending ends the sharing with a message"() {
        const {folder, me} = await two("dies")
        const theirPid = Math.max(...clientsOf(process.pid, folder.path))
        for (let i = 0; i < 4; i++) {
            const mineAlone = () => clientsOf(process.pid, folder.path)
            await until("2 clients", () => mineAlone().length === 2)
            process.kill(
                mineAlone().find((pid) => pid !== theirPid),
                "SIGKILL",
            )
        }
        await until("said", () => me.warnings.some((w) => w.includes("keeps ending")))
    },
    async "unsaved text of a native tab moves into the shared tab"() {
        const folder = new Folder("native")
        await folder.up()
        const me = folder.person()
        me.open = ((open) => async (uri) => {
            const known = me.find(uri)
            const document = await open.call(me, uri)
            // Typed in the file's own tab while the plugin was not yet there.
            if (!known && uri.scheme === "file") document.type(0, "unsaved\n")
            return document
        })(me.open)
        const mine = await me.share(folder.file())
        await until("moved", () => mine.getText() === "unsaved\nalpha\n")
        await until("shared", () => folder.read("a.txt") === "unsaved\nalpha\n")
    },
    async "a native tab whose clean text is unknown is left as it is"() {
        const folder = new Folder("unknown")
        await folder.up()
        const me = folder.person()
        const dirty = new (require("./fake_vscode.cjs").Document)(
            me.renderer,
            Uri.file(folder.file()),
            "typed\nalpha\n",
        )
        dirty.isDirty = true
        me.renderer.documents.push(dirty)
        me.fire("open", dirty)
        await until("said", () => me.errors.some((e) => e.includes("original clean text is unknown")))
        assert.ok(!me.renderer.documents.some((d) => d.uri.scheme === "teamtypev"))
    },
    async "undo takes back one's own text only"() {
        const {folder, me, mine, theirs} = await two("undo")
        await me.vscode.window.showTextDocument(mine)
        mine.type(0, "mine\n")
        theirs.type(theirs.getText().length, "theirs\n")
        await agree("both", folder, [mine, theirs], ["mine", "theirs"])
        await me.commands["teamtypev.undo"]()
        await until("undone", () => folder.read("a.txt") === "alpha\ntheirs\n")
        await me.commands["teamtypev.redo"]()
        await until("redone", () => folder.read("a.txt") === "mine\nalpha\ntheirs\n")
    },
}

/** Seeded edits of 2 people with deaths of the daemon and the client, saves and reloads. */
async function random(seed) {
    let state = seed
    const roll = (n) => Math.floor((((state = (state * 48271) % 2147483647) - 1) / 2147483646) * n)
    let {folder, me, mine, theirs} = await two(`random${seed}`, {"a.txt": "0\n1\n2\n3\n4\n5\n"})
    const parts = []
    let isUp = true
    // More deaths of the client within a minute end the sharing.
    let nKills = 0
    for (let step = 0; step < 60; step++) {
        const [who, document] = roll(2) ? ["m", mine] : ["t", theirs]
        const what = roll(20)
        // At the end of a line, so that no word is typed into another.
        const lines = document.getText().split("\n")
        const line = roll(lines.length - 1)
        const at = lines.slice(0, line + 1).join("\n").length
        const part = `${who}${step};`
        document.type(at, part)
        parts.push(part)
        if (process.env.VERBOSE) console.log(step, part, what, isUp, mine.version)
        if (what === 0) {
            if (isUp) await folder.down()
            else await folder.up()
            isUp = !isUp
        } else if (what === 1 && nKills < 3) {
            const clients = clientsOf(process.pid, folder.path)
            process.kill(clients[roll(clients.length)], "SIGKILL")
            nKills += 1
        } else if (what === 2 && isUp) await mine.save()
        else if (what === 3) {
            await sleep(200)
            await me.stop()
            me = folder.person(me.renderer)
            await sleep(500)
        }
        await sleep(roll(60))
    }
    if (!isUp) await folder.up()
    await agree(`seed ${seed}`, folder, [mine, theirs], parts).catch((error) => {
        if (process.env.VERBOSE) console.log("copies", folder.copies(), me.warnings, me.errors, me.infos)
        throw error
    })
    assert.deepEqual(folder.copies(), [])
}

/** VS Code renames a.txt to b.txt; with `meanwhile`, it does so before the plugin is done. */
async function rename(host, folder, meanwhile, names = ["a.txt", "b.txt"]) {
    const [oldUri, newUri] = names.map((name) => Uri.file(folder.file(name)))
    let waited
    host.fire("willRename", {files: [{oldUri, newUri}], waitUntil: (promise) => (waited = promise)})
    if (!meanwhile) await waited
    fs.renameSync(oldUri.fsPath, newUri.fsPath)
    // VS Code opens plain tabs of some renamed files itself, before it says that it renamed.
    if (fs.statSync(newUri.fsPath).isDirectory()) {
        for (const name of fs.readdirSync(newUri.fsPath)) await host.open(Uri.file(path.join(newUri.fsPath, name)))
    }
    host.fire("didRename", {files: [{oldUri, newUri}]})
    meanwhile?.()
    await waited
    await sleep(500)
}
const sharedTab = (host, file) =>
    host.renderer.documents.find((d) => d.uri.scheme === "teamtypev" && d.fileName === file)
function assertKept(host, document, text) {
    assert.ok(host.renderer.documents.includes(document), "closed")
    assert.equal(document.getText(), text)
    assert.match(host.warnings.join(), /stays open/)
}

async function main() {
    const only = process.env.ONLY ?? ""
    let nFailed = 0
    const all = {...cases}
    for (let seed = 1; seed <= Number(process.env.SEEDS ?? 6); seed++) all[`random seed ${seed}`] = () => random(seed)
    for (const [name, run] of Object.entries(all)) {
        if (!name.includes(only)) continue
        try {
            await run()
            console.log(`ok    ${name}`)
        } catch (error) {
            nFailed += 1
            console.log(`FAIL  ${name}: ${error.stack.split("\n").slice(0, 3).join(" | ").slice(0, 900)}`)
        }
        for (const folder of made.splice(0)) await folder.end().catch(() => {})
    }
    // A failure may be rare: its daemons' logs, journals and files stay.
    if (nFailed) console.log(`kept ${root}`)
    else fs.rmSync(root, {recursive: true, force: true})
    console.log(nFailed ? `session: ${nFailed} failed` : "session: all passed")
    process.exit(nFailed ? 1 : 0)
}
main()
