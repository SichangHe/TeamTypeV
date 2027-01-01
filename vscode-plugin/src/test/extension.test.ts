// SPDX-FileCopyrightText: 2024 blinry <mail@blinry.org>
// SPDX-FileCopyrightText: 2024 zormit <nt4u@kpvn.de>
//
// SPDX-License-Identifier: AGPL-3.0-or-later

import * as assert from "assert"
import * as cp from "child_process"
import * as fs from "fs"
import * as os from "os"
import * as path from "path"
import * as vscode from "vscode"
import {getCursorInfo} from "../cursor"
import {processSelection} from "../extension"

const sleep = (ms: number) => new Promise((resolve) => setTimeout(resolve, ms))

/** Polls `check` until it returns true; fails with `what` after `timeoutMs`. */
async function waitFor(what: string, check: () => boolean | PromiseLike<boolean>, timeoutMs = 60000) {
    const deadline = Date.now() + timeoutMs
    while (!(await check())) {
        assert.ok(Date.now() < deadline, `Timed out waiting for: ${what}`)
        await sleep(200)
    }
}

const N_ROUNDS = 20
const EMACS_IMAGE = "silex/emacs:29"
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
 * daemon in `c`. Uses `TEAMTYPEV_BINARY`, or else the repo's `target/debug/teamtypev`.
 * Needs `nvim` and `docker`.
 */
suite("Extension Test Suite", () => {
    const repo = path.resolve(__dirname, "../../..")
    const bin = process.env.TEAMTYPEV_BINARY ?? path.join(repo, "target/debug/teamtypev")
    const root = fs.mkdtempSync(path.join(os.tmpdir(), "teamtypev-vscode-"))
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
    let emacsProcess: cp.ChildProcess | undefined

    const spawnDaemon = (dir: string, args: string[]) => {
        const fd = fs.openSync(`${dir}.log`, "a")
        const child = cp.spawn(bin, args, {cwd: dir, stdio: ["ignore", fd, fd]})
        children.push(child)
        return child
    }
    const run = (command: string, args: string[]) =>
        new Promise<string>((resolve, reject) =>
            cp.execFile(command, args, (error, stdout) => (error ? reject(error) : resolve(stdout))),
        )
    const nvimExpr = (expr: string) => run("nvim", ["--server", nvimSocket, "--remote-expr", expr])
    const emacsContainer = () => `teamtypev-emacs-${process.pid}-${nEmacsStarts}`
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
        args.push("-v", `${bin}:/usr/local/bin/teamtypev:ro`, "-v", `${root}:${root}`)
        args.push("-v", `${path.join(repo, "emacs-plugin")}:/plugin:ro`, EMACS_IMAGE)
        args.push("emacs", "--batch", "-L", "/plugin", "-l", "teamtypev", "-l", path.join(emacsDir, "driver.el"))
        if (process.env.TEAMTYPEV_EMACS_BINARY) {
            emacsProcess = cp.spawn(
                process.env.TEAMTYPEV_EMACS_BINARY,
                [
                    "--batch",
                    "-Q",
                    "-L",
                    path.join(repo, "emacs-plugin"),
                    "-l",
                    "teamtypev",
                    "-l",
                    path.join(emacsDir, "driver.el"),
                ],
                {stdio: ["ignore", fd, fd], env: {...process.env, DIR: emacsDir}},
            )
            children.push(emacsProcess)
        } else {
            children.push(cp.spawn("docker", args, {stdio: ["ignore", fd, fd]}))
        }
        await waitFor("Emacs tracks the file", async () => (await emacsEval("(and teamtypev--client t)")) === "t")
    }
    const stopEmacs = () => (emacsProcess ? stopChild(emacsProcess) : run("docker", ["rm", "-f", emacsContainer()]))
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
     * `count` lines matching `pattern`.
     */
    const editorsAgreeWith = async (what: string, pattern: RegExp, count: number) => {
        let texts: string[] = []
        try {
            await waitFor(what, async () => {
                texts = [
                    doc.getText(),
                    await nvimExpr(
                        'luaeval(\'table.concat(require("teamtypev.changetracker").get_all_lines_respecting_eol(0), "\\n")\')',
                    ),
                    await emacsEval("(buffer-string)"),
                ]
                texts.push(...[fileA, fileB, fileC].map((file) => fs.readFileSync(file, "utf8")))
                return (texts[0].match(pattern) ?? []).length === count && texts.every((text) => text === texts[0])
            })
        } catch (error) {
            const counts = texts.map((text) => (text.match(pattern) ?? []).length)
            console.log(JSON.stringify({what, texts}))
            throw new Error(`${error}; lines matching in VS Code, Neovim, Emacs, disk a, b, c: ${counts}`)
        }
    }

    suiteSetup(async function () {
        this.timeout(180000)
        console.log(`TeamTypeV live work: ${root}`)
        assert.ok(fs.existsSync(bin), `teamtypev binary not found: ${bin}`)
        for (const dir of [dirA, dirB, dirC]) {
            fs.mkdirSync(path.join(dir, ".teamtypev"), {recursive: true})
        }
        fs.writeFileSync(path.join(dirA, "file.txt"), "seed\n")
        spawnDaemon(dirA, ["share", "--no-join-code", "--show-secret-address"])
        let addr: string | undefined
        await waitFor("sharing daemon prints its peer address", () => {
            addr = fs.readFileSync(`${dirA}.log`, "utf8").match(/peer=\S+/)?.[0]
            return addr !== undefined
        })
        for (const dir of [dirB, dirC]) {
            fs.writeFileSync(path.join(dir, ".teamtypev", "config"), addr + "\n")
        }
        spawnDaemon(dirB, ["join"])
        daemonC = spawnDaemon(dirC, ["join"])
        await waitFor("joining daemons receive file.txt", () => fs.existsSync(fileB) && fs.existsSync(fileC))
        // The extension spawns plain `teamtypev client`.
        process.env.PATH = `${path.dirname(bin)}${path.delimiter}${process.env.PATH}`
        doc = await vscode.workspace.openTextDocument(path.join(dirA, "file.txt"))
        editor = await vscode.window.showTextDocument(doc)
    })

    suiteTeardown(async function () {
        this.timeout(30000)
        if (nEmacsStarts) await stopEmacs().catch(() => undefined)
        await Promise.all(children.map(stopChild))
        // A failure may be rare: the logs, journals and files of a failed run stay.
        if (hasFailed) console.log(`kept ${root}`)
        else if (!process.env.TEAMTYPEV_KEEP_TEST_WORK) fs.rmSync(root, {recursive: true, force: true})
    })

    let hasFailed = false
    teardown(function () {
        hasFailed ||= this.currentTest?.state === "failed"
    })

    test("edits sync between VS Code and a second daemon", async function () {
        this.timeout(240000)
        const extension = vscode.extensions.getExtension("SichangHe.teamtypev")
        assert.ok(extension, "TeamTypeV extension is not installed in the test host")
        await extension.activate()
        await waitFor("VS Code uses the daemon filesystem", () =>
            vscode.workspace.textDocuments.some(
                (candidate) => candidate.uri.scheme === "teamtypev" && candidate.uri.path === fileA,
            ),
        )
        doc = vscode.workspace.textDocuments.find(
            (candidate) => candidate.uri.scheme === "teamtypev" && candidate.uri.path === fileA,
        )!
        editor = await vscode.window.showTextDocument(doc)
        assert.ok((await vscode.commands.getCommands(true)).includes("teamtypev.showCursors"))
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

    test("a selection inside a surrogate pair does not throw", async function () {
        this.timeout(60000)
        assert.ok(await editor.edit((e) => e.insert(new vscode.Position(0, 0), "😀")))
        await waitFor("the shared document contains the emoji", () => fs.readFileSync(fileB, "utf8").startsWith("😀"))
        assert.doesNotThrow(() =>
            processSelection({
                textEditor: editor,
                selections: [new vscode.Selection(0, 1, 0, 1)],
                kind: vscode.TextEditorSelectionChangeKind.Command,
            }),
        )
        assert.ok(await editor.edit((e) => e.delete(new vscode.Range(0, 0, 0, 2))))
    })

    test("VS Code, Neovim, and Emacs type at once", async function () {
        if (process.env.TEAMTYPEV_SKIP_EMACS) this.skip()
        this.timeout(300000)
        const nvimArgs = ["--headless", "--clean", "-n", "--listen", nvimSocket]
        nvimArgs.push("--cmd", `set runtimepath^=${path.join(repo, "nvim-plugin")}`, "file.txt")
        children.push(
            cp.spawn("nvim", nvimArgs, {cwd: dirB, stdio: "ignore", env: {...process.env, TEAMTYPEV_BINARY: bin}}),
        )
        await waitFor("Neovim starts", () => fs.existsSync(nvimSocket))
        await startEmacs()
        await sleep(2000)

        await Promise.all([typeLines.vscode("v"), typeLines.nvim("n"), typeLines.emacs("e")])
        await editorsAgreeWith("every editor holds every typed line", /^[vne]-\d+$/gm, 3 * N_ROUNDS)
    })

    test("Neovim insert mode exchanges text and remote cursors with VS Code", async function () {
        if (process.env.TEAMTYPEV_SKIP_EMACS) this.skip()
        this.timeout(90000)
        await nvimExpr("nvim_input('Goheld-insert-text')")
        try {
            await waitFor("Neovim enters insert mode", async () => (await nvimExpr("mode()")) === "i")
            await waitFor("insert-mode text reaches VS Code before Escape", () =>
                doc.getText().includes("held-insert-text"),
            )
            assert.strictEqual(await nvimExpr("mode()"), "i")

            assert.ok(await editor.edit((edit) => edit.insert(new vscode.Position(0, 0), "remote-during-insert\n")))
            await waitFor(
                "VS Code text reaches Neovim during insert mode",
                async () => (await nvimExpr("getline(1)")) === "remote-during-insert",
            )
            assert.strictEqual(await nvimExpr("mode()"), "i")

            await nvimExpr('nvim_input("\\<CR>insert-cursor-line")')
            await waitFor("new insert-mode text reaches VS Code", () => doc.getText().includes("insert-cursor-line"))
            const cursorLine = await nvimExpr("line('.')")
            try {
                await waitFor(
                    "Neovim insert-mode cursor reaches VS Code",
                    () => getCursorInfo().includes(`${doc.uri}:${cursorLine}`),
                    10000,
                )
            } catch (error) {
                throw new Error(`${error}; expected ${doc.uri}:${cursorLine}; actual ${getCursorInfo()}`)
            }
            assert.strictEqual(await nvimExpr("mode()"), "i")

            editor.selection = new vscode.Selection(0, 5, 0, 5)
            await waitFor("VS Code cursor reaches Neovim during insert mode", async () => {
                const marks = JSON.parse(
                    await nvimExpr(
                        "luaeval('vim.json.encode(vim.api.nvim_buf_get_extmarks(0, vim.api.nvim_get_namespaces().TeamTypeV, 0, -1, {}))')",
                    ),
                ) as number[][]
                return marks.some((mark) => mark[1] === 0 && mark[2] === 5)
            })
            assert.strictEqual(await nvimExpr("mode()"), "i")
        } finally {
            await nvimExpr('nvim_input("\\<Esc>")')
        }
    })

    test("shared saves retain undo and unshared files retain native saves", async function () {
        this.timeout(60000)
        await vscode.window.showTextDocument(doc)
        const before = doc.getText()
        assert.ok(await editor.edit((edit) => edit.insert(new vscode.Position(0, 0), "undo-line\n")))
        await waitFor("shared save settles", () => doc.save())
        assert.strictEqual(doc.isDirty, false)
        await vscode.commands.executeCommand("undo")
        await waitFor(
            "undo reaches both daemons",
            () =>
                doc.getText() === before &&
                fs.readFileSync(fileA, "utf8") === before &&
                fs.readFileSync(fileB, "utf8") === before,
        )
        await vscode.commands.executeCommand("redo")
        await waitFor("redo reaches disk once", () => fs.readFileSync(fileA, "utf8") === `undo-line\n${before}`)
        await waitFor("redo saves", () => doc.save())
        assert.strictEqual(doc.isDirty, false)

        const unsharedFile = path.join(root, "unshared.txt")
        fs.writeFileSync(unsharedFile, "unshared\n")
        const unshared = await vscode.workspace.openTextDocument(unsharedFile)
        const edit = new vscode.WorkspaceEdit()
        edit.insert(unshared.uri, new vscode.Position(0, 0), "native\n")
        assert.ok(await vscode.workspace.applyEdit(edit))
        assert.ok(await unshared.save())
        assert.strictEqual(unshared.uri.scheme, "file")
        assert.strictEqual(fs.readFileSync(unsharedFile, "utf8"), "native\nunshared\n")
    })

    for (const editorName of ["VS Code", "Emacs"])
        test(`outside writes, checkout, and pull survive typing and saves in an open ${editorName} buffer`, async function () {
            if (editorName === "Emacs" && process.env.TEAMTYPEV_SKIP_EMACS) this.skip()
            this.timeout(180000)
            const localDir = editorName === "Emacs" ? dirC : dirA
            const localFile = path.join(localDir, "file.txt")
            const bufferText = async () => (editorName === "Emacs" ? emacsEval("(buffer-string)") : doc.getText())
            const saveBuffer = async () =>
                editorName === "Emacs"
                    ? (await emacsEval("(progn (save-buffer) (not (buffer-modified-p)))")) === "t"
                    : doc.save()
            const git = (...args: string[]) => run("git", ["-C", localDir, ...args])
            await saveBuffer()
            await git("init", "-b", "main")
            await git("config", "user.name", "TeamTypeV Test")
            await git("config", "user.email", "test@example.invalid")
            await git("add", "file.txt")
            await git("commit", "-m", "initial")
            const initial = await bufferText()
            const upstream = path.join(root, `upstream-${editorName}`)
            await run("git", ["clone", localDir, upstream])
            await run("git", ["-C", upstream, "config", "user.name", "TeamTypeV Test"])
            await run("git", ["-C", upstream, "config", "user.email", "test@example.invalid"])
            await git("remote", "add", "upstream", upstream)

            const typingAndSaving = async (prefix: string) => {
                for (let n = 0; n < 12; n++) {
                    if (editorName === "Emacs") {
                        await emacsEval(`(progn (goto-char (point-min)) (insert "${prefix}-${n}\\n"))`)
                    } else {
                        while (
                            !(await editor.edit((edit) => edit.insert(new vscode.Position(0, 0), `${prefix}-${n}\n`)))
                        ) {
                            await sleep(10)
                        }
                    }
                    await waitFor("daemon save succeeds", saveBuffer)
                }
            }
            const checkLines = async (prefix: string, outside: string) => {
                try {
                    await waitFor(`${prefix} converges with disk and the other editors`, async () => {
                        const content = await bufferText()
                        return (
                            content === doc.getText() &&
                            [fileA, fileB, fileC].every((file) => content === fs.readFileSync(file, "utf8")) &&
                            content.includes(outside)
                        )
                    })
                } catch (error) {
                    console.log(
                        JSON.stringify({
                            buffer: doc.getText(),
                            diskA: fs.readFileSync(fileA, "utf8"),
                            diskB: fs.readFileSync(fileB, "utf8"),
                        }),
                    )
                    throw error
                }
                for (let n = 0; n < 12; n++) {
                    assert.strictEqual(
                        doc
                            .getText()
                            .split("\n")
                            .filter((line) => line === `${prefix}-${n}`).length,
                        1,
                    )
                }
                assert.strictEqual(
                    doc
                        .getText()
                        .split("\n")
                        .filter((line) => line === outside).length,
                    1,
                )
                assert.ok(await saveBuffer(), "saved buffer shows as saved")
            }

            const suffix = editorName === "Emacs" ? "-emacs" : ""
            const typing = typingAndSaving(`outside-typing${suffix}`)
            fs.appendFileSync(localFile, `outside-line${suffix}\n`)
            await typing
            await checkLines(`outside-typing${suffix}`, `outside-line${suffix}`)
            await git("add", "file.txt")
            await git("commit", "-m", "typing and outside write")

            await git("branch", "checkout-target")
            await git("switch", "checkout-target")
            fs.appendFileSync(localFile, `checkout-line${suffix}\n`)
            await waitFor("branch change reaches the editor", async () =>
                (await bufferText()).includes(`checkout-line${suffix}`),
            )
            await git("add", "file.txt")
            await git("commit", "-m", "checkout text")
            await git("switch", "main")
            await waitFor(
                "switch to main reaches the editor",
                async () => !(await bufferText()).includes(`checkout-line${suffix}`),
            )
            const checkout = git("checkout", "--force", "checkout-target")
            const checkoutTyping = typingAndSaving(`checkout-typing${suffix}`)
            await checkout
            await checkoutTyping
            await checkLines(`checkout-typing${suffix}`, `checkout-line${suffix}`)
            await git("add", "file.txt")
            await git("commit", "-m", "checkout typing")

            await run("git", ["-C", upstream, "fetch", "origin"])
            await run("git", ["-C", upstream, "reset", "--hard", "origin/checkout-target"])
            fs.writeFileSync(path.join(upstream, "file.txt"), (await bufferText()) + `pull-line${suffix}\n`)
            await run("git", ["-C", upstream, "add", "file.txt"])
            await run("git", ["-C", upstream, "commit", "-m", "pull text"])
            fs.writeFileSync(
                path.join(localDir, ".git", "hooks", "post-merge"),
                "#!/bin/sh\ntouch .teamtypev/pull-started\nwhile [ ! -f .teamtypev/typing-started ]; do sleep 0.01; done\n",
                {mode: 0o755},
            )
            const pull = git("pull", "--ff-only", "upstream", "main")
            await waitFor("pull passes its dirty-worktree check", () =>
                fs.existsSync(path.join(localDir, ".teamtypev", "pull-started")),
            )
            const pullTyping = typingAndSaving(`pull-typing${suffix}`)
            fs.writeFileSync(path.join(localDir, ".teamtypev", "typing-started"), "")
            await pull
            await pullTyping
            await checkLines(`pull-typing${suffix}`, `pull-line${suffix}`)
            assert.ok(doc.getText().includes(initial.trimEnd()), "initial text survives")
        })

    test("the Emacs person drops out and returns while the others type", async function () {
        if (process.env.TEAMTYPEV_SKIP_EMACS) this.skip()
        this.timeout(300000)
        const others = Promise.all([typeLines.vscode("away-v"), typeLines.nvim("away-n")])
        await sleep(300)
        await stopEmacs()
        daemonC.kill()
        await waitFor("daemon C stops", () => daemonC.exitCode !== null || daemonC.signalCode !== null)
        fs.rmSync(path.join(dirC, ".teamtypev", "socket"), {force: true})
        await others

        daemonC = spawnDaemon(dirC, ["join"])
        await waitFor("daemon C returns", () => fs.existsSync(path.join(dirC, ".teamtypev", "socket")))
        await startEmacs()
        await typeLines.emacs("back-e")
        await editorsAgreeWith("lines typed during the absence reach everyone once", /^away-[vn]-\d+$/gm, 2 * N_ROUNDS)
        await editorsAgreeWith("lines typed after the return reach everyone", /^back-e-\d+$/gm, N_ROUNDS)
    })
    test("an agent edits while Neovim and Emacs type and VS Code watches", async function () {
        if (process.env.TEAMTYPEV_SKIP_EMACS) this.skip()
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

    test("renaming a file that others type in opens a shared tab of its new name", async () => {
        const [before, after] = ["ren.txt", "renamed.txt"].map((name) => path.join(dirA, name))
        fs.writeFileSync(before, "mine\n")
        const theirs = path.join(dirB, "ren.txt")
        await waitFor("the file reaches Neovim's side", () => fs.existsSync(theirs))
        await nvimExpr(`nvim_command('stopinsert | edit ${theirs}')`)
        await vscode.window.showTextDocument(await vscode.workspace.openTextDocument(before))
        const shared = (file: string) => {
            const uri = vscode.window.activeTextEditor?.document.uri
            return uri?.scheme === "teamtypev" && uri.fsPath === file
        }
        await waitFor("the shared tab", () => shared(before))
        const typing =
            "lua local b, n = vim.api.nvim_get_current_buf(), 0 _G.t = vim.uv.new_timer() " +
            "_G.t:start(0, 30, vim.schedule_wrap(function() n = n + 1 " +
            "if n > 100 then _G.t:stop() else vim.api.nvim_buf_set_lines(b, -1, -1, true, {'N' .. n}) end end))"
        await nvimExpr(`nvim_command("${typing}")`)
        await waitFor("their typing", () => vscode.window.activeTextEditor!.document.getText().includes("N5"))
        const type = new vscode.WorkspaceEdit()
        type.insert(vscode.window.activeTextEditor!.document.uri, new vscode.Position(0, 0), "unsaved\n")
        // Refused, and nothing applied, if their text came in between.
        for (let i = 0; i < 20 && !(await vscode.workspace.applyEdit(type)); i++) {}
        const rename = new vscode.WorkspaceEdit()
        rename.renameFile(vscode.Uri.file(before), vscode.Uri.file(after))
        assert.ok(await vscode.workspace.applyEdit(rename))
        await waitFor("the shared tab of the new name", () => shared(after), 15000)
        assert.ok(vscode.window.activeTextEditor!.document.getText().startsWith("unsaved\nmine\n"))
    })
})
