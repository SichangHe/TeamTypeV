// SPDX-FileCopyrightText: 2024 blinry <mail@blinry.org>
// SPDX-FileCopyrightText: 2024 zormit <nt4u@kpvn.de>
//
// SPDX-License-Identifier: AGPL-3.0-or-later

import * as assert from "assert"
import * as cp from "child_process"
import * as fs from "fs"
import * as os from "os"
import * as path from "path"
import * as net from "net"
import * as vscode from "vscode"
import {saveDocument} from "../extension"

const sleep = (ms: number) => new Promise((resolve) => setTimeout(resolve, ms))

/** Polls `check` until it returns true; fails with `what` after `timeoutMs`. */
async function waitFor(what: string, check: () => boolean | Promise<boolean>, timeoutMs = 60000) {
    const deadline = Date.now() + timeoutMs
    while (!(await check())) {
        assert.ok(Date.now() < deadline, `Timed out waiting for: ${what}`)
        await sleep(200)
    }
}

const N_ROUNDS = 20
const EMACS_IMAGE = "silex/emacs:29"

/** Sends real X11 keystrokes to whichever control has keyboard focus. */
const X11_TYPE = `
import ctypes, sys, time
x = ctypes.CDLL('libX11.so.6')
t = ctypes.CDLL('libXtst.so.6')
x.XOpenDisplay.restype = ctypes.c_void_p
x.XStringToKeysym.argtypes = [ctypes.c_char_p]
x.XStringToKeysym.restype = ctypes.c_ulong
x.XKeysymToKeycode.argtypes = [ctypes.c_void_p, ctypes.c_ulong]
t.XTestFakeKeyEvent.argtypes = [ctypes.c_void_p, ctypes.c_uint, ctypes.c_int, ctypes.c_ulong]
x.XFlush.argtypes = [ctypes.c_void_p]
d = x.XOpenDisplay(None)
assert d
for c in sys.argv[1]:
    sym = 0xff0d if c == '\\n' else ord(c)
    key = x.XKeysymToKeycode(d, sym)
    assert key
    t.XTestFakeKeyEvent(d, key, 1, 0)
    t.XTestFakeKeyEvent(d, key, 0, 0)
    x.XFlush(d)
    time.sleep(.02)
`
/** Evaluates one expression per `cmd.N` file in `DIR` and writes its value to `out.N`. */
const EMACS_DRIVER = `
(let ((n 0) (dir (getenv "DIR")))
  (while t
    (let ((command (format "%s/cmd.%d" dir n)))
      (if (file-exists-p command)
          (let ((value (eval (read (with-temp-buffer (insert-file-contents command) (buffer-string))))))
            (write-region (format "%s" value) nil (format "%s/out.%d.tmp" dir n))
            (rename-file (format "%s/out.%d.tmp" dir n) (format "%s/out.%d" dir n))
            (setq n (1+ n)))
        (accept-process-output nil 0.05)))))
`

/**
 * Live trial with three people in one session: VS Code on the sharing daemon in `a`, a headless
 * Neovim on a joining daemon in `b`, and an Emacs (docker image `silex/emacs:29`) on a joining
 * daemon in `c`. Uses `TEAMTYPE_BINARY`, or else the repo's `target/debug/teamtype`.
 * Needs `nvim` and `docker`.
 */
suite("Extension Test Suite", () => {
    const repo = path.resolve(__dirname, "../../..")
    const bin = process.env.TEAMTYPE_BINARY ?? path.join(repo, "target/debug/teamtype")
    const root = fs.mkdtempSync(path.join(os.tmpdir(), "teamtype-vscode-"))
    const [dirA, dirB, dirC] = ["a", "b", "c"].map((name) => path.join(root, name))
    const [fileA, fileB, fileC] = [dirA, dirB, dirC].map((dir) => path.join(dir, "file.txt"))
    const children: cp.ChildProcess[] = []
    const nvimSocket = path.join(root, "b.nvim")
    let doc: vscode.TextDocument
    let editor: vscode.TextEditor
    let daemonC: cp.ChildProcess
    let emacsDir = ""
    let nEmacsStarts = 0
    let nEmacsCommands = 0

    const spawnDaemon = (dir: string, args: string[]) => {
        const fd = fs.openSync(`${dir}.log`, "a")
        const child = cp.spawn(bin, [...args, "--no-sync-vcs"], {cwd: dir, stdio: ["ignore", fd, fd]})
        children.push(child)
        return child
    }
    const run = (command: string, args: string[]) =>
        new Promise<string>((resolve, reject) =>
            cp.execFile(command, args, (error, stdout) => (error ? reject(error) : resolve(stdout))),
        )
    const nvimExpr = (expr: string) => run("nvim", ["--server", nvimSocket, "--remote-expr", expr])
    const emacsContainer = () => `teamtype-emacs-${process.pid}-${nEmacsStarts}`
    const startEmacs = async () => {
        nEmacsStarts++
        nEmacsCommands = 0
        emacsDir = path.join(root, `emacs.${nEmacsStarts}`)
        fs.mkdirSync(emacsDir)
        fs.writeFileSync(path.join(emacsDir, "driver.el"), `(find-file "${fileC}")\n${EMACS_DRIVER}`)
        const uid = `${process.getuid?.()}:${process.getgid?.()}`
        const fd = fs.openSync(`${emacsDir}.log`, "a")
        // The work directory keeps its path because the daemon rejects files outside its directory.
        const args = [
            "run",
            "--rm",
            "--name",
            emacsContainer(),
            "--user",
            uid,
            "-e",
            "HOME=/tmp",
            "-e",
            `DIR=${emacsDir}`,
        ]
        args.push("-v", `${bin}:/usr/local/bin/teamtype:ro`, "-v", `${root}:${root}`)
        args.push("-v", `${path.join(repo, "emacs-plugin")}:/plugin:ro`, EMACS_IMAGE)
        args.push("emacs", "--batch", "-L", "/plugin", "-l", "teamtype", "-l", path.join(emacsDir, "driver.el"))
        children.push(cp.spawn("docker", args, {stdio: ["ignore", fd, fd]}))
        await waitFor("Emacs tracks the file", async () => (await emacsEval("(and teamtype--client t)")) === "t")
    }
    const stopEmacs = () => run("docker", ["rm", "-f", emacsContainer()])
    const stopChild = (child: cp.ChildProcess) => {
        if (child.exitCode !== null || child.signalCode !== null) return Promise.resolve()
        return new Promise<void>((resolve) => {
            let settled = false
            const finish = () => {
                if (settled) return
                settled = true
                clearTimeout(timer)
                resolve()
            }
            const timer = setTimeout(() => {
                child.kill("SIGKILL")
                finish()
            }, 5000)
            child.once("close", finish)
            child.once("exit", finish)
            child.once("error", finish)
            child.kill()
        })
    }
    /** Evaluates `expr` in the Emacs buffer of the shared file and returns its printed value. */
    const emacsEval = async (expr: string) => {
        const n = nEmacsCommands++
        const command = path.join(emacsDir, `cmd.${n}`)
        fs.writeFileSync(`${command}.tmp`, `(with-current-buffer (find-buffer-visiting "${fileC}") ${expr})`)
        fs.renameSync(`${command}.tmp`, command)
        const out = path.join(emacsDir, `out.${n}`)
        await waitFor(`Emacs answers ${expr}`, () => fs.existsSync(out))
        return fs.readFileSync(out, "utf8")
    }
    const typeLines = {
        vscode: async (prefix: string) => {
            for (let round = 0; round < N_ROUNDS; round++) {
                while (!(await editor.edit((e) => e.insert(new vscode.Position(1, 0), `${prefix}-${round}\n`)))) {
                    await sleep(10)
                }
                await sleep(20)
            }
        },
        nvim: async (prefix: string) => {
            for (let round = 0; round < N_ROUNDS; round++) {
                await nvimExpr(`nvim_buf_set_lines(0, 1, 1, 0, ['${prefix}-${round}'])`)
            }
        },
        emacs: async (prefix: string) => {
            for (let round = 0; round < N_ROUNDS; round++) {
                await emacsEval(
                    `(save-excursion (goto-char (point-min)) (forward-line 1) (insert "${prefix}-${round}\\n"))`,
                )
            }
        },
    }
    /**
     * Passes once all three editors, and the file on each daemon's disk, show the same text with
     * `count` lines matching `pattern`. VS Code saves its file itself; the daemons write the others.
     */
    const editorsAgreeWith = async (what: string, pattern: RegExp, count: number) => {
        let texts: string[] = []
        try {
            await waitFor(what, async () => {
                texts = [
                    doc.getText(),
                    await nvimExpr('join(getline(1, "$"), "\\n") .. "\\n"'),
                    await emacsEval("(buffer-string)"),
                ]
                texts.push(...[fileA, fileB, fileC].map((file) => fs.readFileSync(file, "utf8")))
                return (texts[0].match(pattern) ?? []).length === count && texts.every((text) => text === texts[0])
            })
        } catch (error) {
            const counts = texts.map((text) => (text.match(pattern) ?? []).length)
            const diskLines = texts[3]?.split("\n") ?? []
            const differences = texts.map((text) =>
                text.split("\n").findIndex((line, index) => line !== diskLines[index]),
            )
            throw new Error(
                `${error}; lines matching in VS Code, Neovim, Emacs, disk a, b, c: ${counts}; first differing line from disk a: ${differences}; matching lines: ${texts[0]?.match(pattern)}`,
            )
        }
    }

    suiteSetup(async function () {
        this.timeout(180000)
        assert.ok(fs.existsSync(bin), `teamtype binary not found: ${bin}`)
        for (const dir of [dirA, dirB, dirC]) {
            fs.mkdirSync(path.join(dir, ".teamtype"), {recursive: true})
        }
        fs.writeFileSync(path.join(dirA, "file.txt"), "seed\n")
        spawnDaemon(dirA, ["share", "--no-join-code", "--show-secret-address"])
        let addr: string | undefined
        await waitFor("sharing daemon prints its peer address", () => {
            addr = fs.readFileSync(`${dirA}.log`, "utf8").match(/peer=\S+/)?.[0]
            return addr !== undefined
        })
        for (const dir of [dirB, dirC]) {
            fs.writeFileSync(path.join(dir, ".teamtype", "config"), addr + "\n")
        }
        spawnDaemon(dirB, ["join"])
        daemonC = spawnDaemon(dirC, ["join"])
        await waitFor("joining daemons receive file.txt", () => fs.existsSync(fileB) && fs.existsSync(fileC))
        // The extension spawns plain `teamtype client`.
        process.env.PATH = `${path.dirname(bin)}${path.delimiter}${process.env.PATH}`
        doc = await vscode.workspace.openTextDocument(path.join(dirA, "file.txt"))
        editor = await vscode.window.showTextDocument(doc)
        await waitFor("the daemon has opened the VS Code document", () => {
            const opened = path.join(dirA, ".teamtype", "open-files")
            return fs.existsSync(opened) && fs.readFileSync(opened, "utf8").includes("file.txt")
        })
        await sleep(100)
    })

    suiteTeardown(async function () {
        this.timeout(30000)
        await stopEmacs().catch(() => undefined)
        await Promise.all(children.map(stopChild))
        if (process.env.TEAMTYPE_KEEP_TEST_FILES) console.log(`Kept test files: ${root}`)
        else fs.rmSync(root, {recursive: true, force: true})
    })

    test("edits sync between VS Code and a second daemon", async function () {
        this.timeout(240000)
        const extension = vscode.extensions.getExtension("teamtype.teamtype")
        assert.ok(extension, "Teamtype extension is not installed in the test host")
        await extension.activate()
        assert.ok((await vscode.commands.getCommands(true)).includes("teamtype.showCursors"))
        const readB = () => fs.readFileSync(fileB, "utf8")

        // (1) VS Code -> daemon B's file on disk. Retry typing until the client has opened the file.
        let n = 0
        await waitFor("typed text reaches daemon B's file", () => {
            if (readB().includes("typed-in-vscode")) return true
            if (n++ % 25 === 0) {
                void editor.edit((e) => e.insert(new vscode.Position(0, 0), "typed-in-vscode\n"))
            }
            return false
        })

        // (2) Daemon B's file -> VS Code document.
        fs.writeFileSync(fileB, readB() + "written-in-b\n")
        await waitFor("daemon B's change appears in VS Code", () => doc.getText().includes("written-in-b"))
    })

    test("VS Code, Neovim, and Emacs type at once", async function () {
        this.timeout(300000)
        const nvimArgs = ["--headless", "--clean", "-n", "--listen", nvimSocket]
        nvimArgs.push("--cmd", `set runtimepath^=${path.join(repo, "nvim-plugin")}`, "file.txt")
        children.push(
            cp.spawn("nvim", nvimArgs, {cwd: dirB, stdio: "ignore", env: {...process.env, TEAMTYPE_BINARY: bin}}),
        )
        await waitFor("Neovim starts", () => fs.existsSync(nvimSocket))
        await startEmacs()
        await sleep(2000)

        await Promise.all([typeLines.vscode("v"), typeLines.nvim("n"), typeLines.emacs("e")])
        await editorsAgreeWith("every editor holds every typed line", /^[vne]-\d+$/gm, 3 * N_ROUNDS)
    })

    test("the Emacs person drops out and returns while the others type", async function () {
        this.timeout(300000)
        const others = Promise.all([typeLines.vscode("away-v"), typeLines.nvim("away-n")])
        await sleep(300)
        await stopEmacs()
        daemonC.kill()
        await waitFor("daemon C stops", () => daemonC.exitCode !== null || daemonC.signalCode !== null)
        fs.rmSync(path.join(dirC, ".teamtype", "socket"), {force: true})
        await others

        daemonC = spawnDaemon(dirC, ["join"])
        await waitFor("daemon C returns", () => fs.existsSync(path.join(dirC, ".teamtype", "socket")))
        await startEmacs()
        await typeLines.emacs("back-e")
        await editorsAgreeWith("lines typed during the absence reach everyone once", /^away-[vn]-\d+$/gm, 2 * N_ROUNDS)
        await editorsAgreeWith("lines typed after the return reach everyone", /^back-e-\d+$/gm, N_ROUNDS)
    })
    test("checkout, fast-forward pull, and outside writes reach every open editor", async function () {
        this.timeout(360000)
        for (const [index, dir] of [dirA, dirB, dirC].entries()) {
            const git = (...args: string[]) => run("git", ["-C", dir, ...args])
            const upstream = path.join(root, `upstream-${index}`)
            const upstreamGit = (...args: string[]) => run("git", ["-C", upstream, ...args])
            await git("init", "-b", "main")
            await git("add", "file.txt")
            await git("-c", "user.name=Test", "-c", "user.email=test@example.org", "commit", "-m", "seed")
            await run("git", ["clone", "--quiet", dir, upstream])
            const upstreamFile = path.join(upstream, "file.txt")
            fs.appendFileSync(upstreamFile, `checkout-${index}\n`)
            await upstreamGit("-c", "user.name=Test", "-c", "user.email=test@example.org", "commit", "-am", "checkout")
            await git("fetch", upstream, "main")
            await git("checkout", "-b", "outside", "FETCH_HEAD")
            await editorsAgreeWith(
                `checkout in editor ${index} reaches everyone`,
                new RegExp(`^checkout-${index}$`, "gm"),
                1,
            )

            fs.appendFileSync(upstreamFile, `pull-${index}\n`)
            await upstreamGit("-c", "user.name=Test", "-c", "user.email=test@example.org", "commit", "-am", "pull")
            await git("pull", "--ff-only", upstream, "main")
            await editorsAgreeWith(`pull in editor ${index} reaches everyone`, new RegExp(`^pull-${index}$`, "gm"), 1)

            const typing = Promise.all([
                typeLines.vscode(`outside-${index}-v`),
                typeLines.nvim(`outside-${index}-n`),
                typeLines.emacs(`outside-${index}-e`),
            ])
            fs.appendFileSync(path.join(dir, "file.txt"), `outside-${index}\n`)
            await typing
            await editorsAgreeWith(
                `outside write in editor ${index} reaches everyone`,
                new RegExp(`^outside-${index}$`, "gm"),
                1,
            )
            await editorsAgreeWith(
                `typing beside outside write ${index} survives`,
                new RegExp(`^outside-${index}-[vne]-\\d+$`, "gm"),
                3 * N_ROUNDS,
            )
        }
        const saving = emacsEval("(save-buffer)")
        await Promise.all([saving, typeLines.vscode("save-v"), typeLines.nvim("save-n"), typeLines.emacs("save-e")])
        await editorsAgreeWith("typing during an editor save survives", /^save-[vne]-\d+$/gm, 3 * N_ROUNDS)
    })
    test("an agent edits while Neovim and Emacs type and VS Code watches", async function () {
        this.timeout(300000)
        const typing = Promise.all([typeLines.nvim("agent-n"), typeLines.emacs("agent-e")])
        // The agent reads the file from disk, and rereads and retries when it changed under it, as
        // a real agent would.
        await waitFor("the agent edit is accepted", async () => {
            const snapshot = fs.readFileSync(fileC, "utf8")
            const args = ["agent-edit", "--directory", dirC, "--file", "file.txt"]
            args.push("--old", snapshot, "--new", snapshot + "agent-line\n")
            return run(bin, args).then(
                () => true,
                () => false,
            )
        })
        await typing
        await editorsAgreeWith("the agent line reaches every editor", /^agent-line$/gm, 1)
        await editorsAgreeWith("lines typed next to the agent reach everyone", /^agent-[ne]-\d+$/gm, 2 * N_ROUNDS)
    })

    test("outside writes keep integrated terminal keyboard focus", async function () {
        this.timeout(90000)
        const marker = `/tmp/teamtypefocus${process.pid}`
        const terminal = vscode.window.createTerminal({name: "focus regression", shellPath: "/bin/sh"})
        try {
            terminal.show(false)
            await vscode.commands.executeCommand("workbench.action.terminal.focus")
            await sleep(1000)
            fs.appendFileSync(fileA, "terminal-outside\n")
            saveDocument(doc)
            await waitFor("outside text arrives with terminal focused", () => {
                const text = doc.getText()
                return (
                    text.includes("terminal-outside\n") &&
                    [fileA, fileB, fileC].every((file) => fs.readFileSync(file, "utf8") === text)
                )
            })
            await run("python3", ["-c", X11_TYPE, `touch ${marker}\n`])
            await waitFor("keystrokes reach the terminal shell", () => fs.existsSync(marker), 10000)
            assert.ok(!doc.getText().includes(`touch ${marker}`))
        } finally {
            terminal.dispose()
            fs.rmSync(marker, {force: true})
        }
    })

    test("outside writes preserve earlier undo history", async function () {
        this.timeout(90000)
        await vscode.window.showTextDocument(doc)
        await vscode.commands.executeCommand("workbench.action.focusActiveEditorGroup")
        await editor.edit((edit) => edit.insert(new vscode.Position(0, 0), "undo-anchor\n"))
        await editorsAgreeWith("undo anchor is saved everywhere", /^undo-anchor$/gm, 1)
        await sleep(100)
        editor.selection = new vscode.Selection(1, 0, 1, 0)
        fs.appendFileSync(fileA, "undo-outside\n")
        saveDocument(doc)
        await editorsAgreeWith("outside edit settles before undo", /^undo-outside$/gm, 1)
        assert.equal(editor.selection.active.line, 1)
        assert.equal(editor.selection.active.character, 0)
        for (let n = 0; n < 12 && doc.getText().includes("undo-anchor\n"); n++) {
            await vscode.commands.executeCommand("undo")
            await sleep(200)
        }
        assert.ok(!doc.getText().includes("undo-anchor\n"), "The preexisting edit remains reachable through undo")
    })

    test("autosave reads no whole file after each keystroke", async function () {
        this.timeout(30000)
        editor = await vscode.window.showTextDocument(doc)
        await waitFor("earlier saves finish", () => !doc.isDirty)
        const nativeFs: typeof fs = require("fs")
        const original = nativeFs.readFileSync
        let reads = 0
        nativeFs.readFileSync = ((...args: Parameters<typeof fs.readFileSync>) => {
            if (args[0] === fileA) reads++
            return original(...args)
        }) as typeof fs.readFileSync
        try {
            for (let i = 0; i < 5; i++) {
                await editor.edit((edit) => edit.insert(new vscode.Position(1, 0), `read-cost-${i}\n`))
                await waitFor("keystroke autosaves", () => !doc.isDirty)
            }
            assert.ok(reads <= 1, `${reads} whole-file reads for five keystrokes`)
        } finally {
            nativeFs.readFileSync = original
        }
    })

    test("outside changes to a background tab do not revert the active tab", async function () {
        this.timeout(30000)
        await waitFor("shared file is saved", () => !doc.isDirty)
        const other = await vscode.workspace.openTextDocument({content: "unrelated unsaved text\n"})
        await vscode.window.showTextDocument(other)
        fs.appendFileSync(fileA, "background-outside\n")
        const edit = new vscode.WorkspaceEdit()
        edit.insert(doc.uri, new vscode.Position(1, 0), "background-typing\n")
        await vscode.workspace.applyEdit(edit)
        await waitFor(
            "background autosave completes",
            () =>
                !doc.isDirty &&
                doc.getText().includes("background-outside\n") &&
                doc.getText().includes("background-typing\n"),
        )
        assert.equal(vscode.window.activeTextEditor?.document, other)
        assert.equal(other.getText(), "unrelated unsaved text\n")
        editor = await vscode.window.showTextDocument(doc)
    })

    test("switching tabs during timestamp refresh preserves the other tab's unsaved text", async function () {
        this.timeout(30000)
        const file = path.join(root, "unrelated.txt")
        fs.writeFileSync(file, "on disk\n")
        const other = await vscode.workspace.openTextDocument(file)
        const otherEditor = await vscode.window.showTextDocument(other)
        await otherEditor.edit((edit) => edit.insert(new vscode.Position(0, 0), "unsaved\n"))
        const expected = other.getText()
        editor = await vscode.window.showTextDocument(doc)
        await waitFor("shared document saves", () => !doc.isDirty)
        const execute = vscode.commands.executeCommand
        let intercepted = false
        vscode.commands.executeCommand = async <T>(command: string, ...args: unknown[]): Promise<T> => {
            if (command === "workbench.action.files.revert") {
                intercepted = true
                await vscode.window.showTextDocument(other)
            }
            return execute<T>(command, ...args)
        }
        try {
            fs.appendFileSync(fileA, "tab-switch-outside\n")
            await editor.edit((edit) => edit.insert(new vscode.Position(1, 0), "tab-switch-typing\n"))
            await waitFor(
                "timestamp refresh starts",
                () =>
                    intercepted ||
                    (!doc.isDirty &&
                        doc.getText().includes("tab-switch-outside\n") &&
                        doc.getText().includes("tab-switch-typing\n")),
            )
            await vscode.window.showTextDocument(other)
            await waitFor("timestamp refresh finishes with both buffers intact", () => {
                assert.equal(other.getText(), expected, "The other tab was reverted")
                return (
                    !doc.isDirty &&
                    doc.getText().includes("tab-switch-outside\n") &&
                    doc.getText().includes("tab-switch-typing\n")
                )
            })
        } finally {
            vscode.commands.executeCommand = execute
            await other.save()
            editor = await vscode.window.showTextDocument(doc)
        }
    })

    test("non-UTF-8 and NUL files retain ordinary autosave", async function () {
        this.timeout(30000)
        const fileConfig = vscode.workspace.getConfiguration("files")
        const previousEncoding = fileConfig.inspect<string>("encoding")?.globalValue
        try {
            for (const [name, bytes, encoding] of [
                ["latin1", Buffer.from([0x63, 0x61, 0x66, 0xe9, 10]), "windows1252"],
                ["utf16", Buffer.from("\ufeffwide\n", "utf16le"), "utf16le"],
                ["nul", Buffer.from("text\n".repeat(200) + "nul\0text\n"), "utf8"],
            ] as const) {
                const uri = vscode.Uri.file(path.join(dirA, `${name}.txt`))
                fs.writeFileSync(uri.fsPath, bytes)
                await vscode.workspace
                    .getConfiguration("files", uri)
                    .update("encoding", encoding, vscode.ConfigurationTarget.Global)
                const encoded = await vscode.workspace.openTextDocument(uri)
                const encodedEditor = await vscode.window.showTextDocument(encoded)
                await sleep(300)
                await encodedEditor.edit((edit) => edit.insert(new vscode.Position(0, 0), "typed-"))
                await waitFor(
                    `${name} autosaves`,
                    () =>
                        !encoded.isDirty &&
                        fs
                            .readFileSync(uri.fsPath)
                            .includes(Buffer.from("typed-", name === "utf16" ? "utf16le" : "utf8")),
                )
                await vscode.commands.executeCommand("workbench.action.closeActiveEditor")
            }
        } finally {
            await fileConfig.update("encoding", previousEncoding, vscode.ConfigurationTarget.Global)
            editor = await vscode.window.showTextDocument(doc)
        }
    })

    test("a failed autosave restores the outside file's modification time", async function () {
        this.timeout(20000)
        const file = path.join(dirA, "failed-save.txt")
        fs.writeFileSync(file, "old\n")
        const failed = await vscode.workspace.openTextDocument(file)
        const failedEditor = await vscode.window.showTextDocument(failed)
        await waitFor("failure test document opens", () =>
            fs.readFileSync(path.join(dirA, ".teamtype", "open-files"), "utf8").includes("failed-save.txt"),
        )
        await sleep(100)
        const baseline = fs.statSync(file)
        fs.writeFileSync(file, "external\n")
        const outsideMtime = fs.statSync(file).mtime.getTime()
        let prepared = false
        const listener = vscode.workspace.onWillSaveTextDocument((event) => {
            if (event.document !== failed) return
            event.waitUntil(
                sleep(700).then(() => {
                    prepared = fs.statSync(file).mtime.getTime() === baseline.mtime.getTime()
                    fs.chmodSync(file, 0o400)
                    return []
                }),
            )
        })
        try {
            await failedEditor.edit((edit) => edit.insert(new vscode.Position(0, 0), "typed\n"))
            await waitFor(
                "failed native save restores outside metadata",
                () => prepared && failed.isDirty && fs.statSync(file).mtime.getTime() === outsideMtime,
                10000,
            )
            assert.equal(fs.readFileSync(file, "utf8"), "external\n")
            listener.dispose()
            fs.chmodSync(file, baseline.mode & 0o777)
            fs.writeFileSync(file, "outside after failed save\n")
            await waitFor(
                "outside write after failure reaches the editor promptly",
                () => failed.getText().includes("outside after failed save\n"),
                5000,
            )
            await failedEditor.edit((edit) => edit.insert(new vscode.Position(0, 0), "retry\n"))
            await waitFor(
                "retry saves the reconciled outside write",
                () => !failed.isDirty && fs.readFileSync(file, "utf8").includes("outside after failed save\n"),
                5000,
            )
        } finally {
            listener.dispose()
            fs.chmodSync(file, baseline.mode & 0o777)
            editor = await vscode.window.showTextDocument(doc)
        }
    })

    test("a legacy daemon receives only its supported methods and saving still works", async function () {
        this.timeout(30000)
        const directory = path.join(root, "legacy")
        fs.mkdirSync(path.join(directory, ".teamtype"), {recursive: true})
        const file = path.join(directory, "legacy.txt")
        fs.writeFileSync(file, "legacy\n")
        const methods: string[] = []
        const fileConfig = vscode.workspace.getConfiguration("files")
        const conflictPolicy = fileConfig.inspect<string>("saveConflictResolution")?.globalValue
        const sockets = new Set<net.Socket>()
        const server = net.createServer((socket) => {
            sockets.add(socket)
            socket.on("close", () => sockets.delete(socket))
            let pending = ""
            socket.on("data", (data) => {
                pending += data.toString()
                while (pending.includes("\n")) {
                    const end = pending.indexOf("\n")
                    const message = JSON.parse(pending.slice(0, end))
                    pending = pending.slice(end + 1)
                    methods.push(message.method)
                    if (message.id === undefined) continue
                    const supported = ["open", "edit", "cursor", "close"].includes(message.method)
                    const response = supported
                        ? {id: message.id, result: "success"}
                        : {id: null, error: {code: -32601, message: "Unknown method"}}
                    socket.write(JSON.stringify({jsonrpc: "2.0", ...response}) + "\n")
                }
            })
        })
        await new Promise<void>((resolve) => server.listen(path.join(directory, ".teamtype", "socket"), resolve))
        try {
            const legacy = await vscode.workspace.openTextDocument(file)
            const legacyEditor = await vscode.window.showTextDocument(legacy)
            await waitFor("legacy open succeeds", () => methods.includes("open"))
            await sleep(200)
            await legacyEditor.edit((edit) => edit.insert(new vscode.Position(0, 0), "typed\n"))
            await waitFor(
                "legacy save writes the buffer",
                async () => {
                    await legacy.save()
                    return fs.readFileSync(file, "utf8") === legacy.getText() && !legacy.isDirty
                },
                10000,
            )
            fs.appendFileSync(file, "outside\n")
            await waitFor("native reload uses a legacy edit", () => legacy.getText().includes("outside\n"))
            await sleep(300)
            await fileConfig.update("saveConflictResolution", "overwriteFileOnDisk", vscode.ConfigurationTarget.Global)
            fs.appendFileSync(file, "dirty-outside\n")
            await legacyEditor.edit((edit) => edit.insert(new vscode.Position(0, 0), "after-reload\n"))
            await waitFor(
                "legacy autosave works after native reload",
                () => fs.readFileSync(file, "utf8") === legacy.getText() && !legacy.isDirty,
                10000,
            )
            assert.ok(methods.includes("edit"))
            assert.ok(
                methods.every((method) => ["open", "edit", "cursor", "close"].includes(method)),
                methods.join(", "),
            )
            await vscode.commands.executeCommand("workbench.action.closeActiveEditor")
        } finally {
            await fileConfig.update("saveConflictResolution", conflictPolicy, vscode.ConfigurationTarget.Global)
            for (const socket of sockets) socket.destroy()
            await new Promise<void>((resolve) => server.close(() => resolve()))
            editor = await vscode.window.showTextDocument(doc)
        }
    })
})
