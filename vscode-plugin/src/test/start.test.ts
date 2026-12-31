// SPDX-FileCopyrightText: 2026 Sichang He
//
// SPDX-License-Identifier: AGPL-3.0-or-later

import * as assert from "assert"
import * as cp from "child_process"
import * as fs from "fs"
import * as os from "os"
import * as path from "path"
import * as vscode from "vscode"

const sleep = (ms: number) => new Promise((resolve) => setTimeout(resolve, ms))

/** Uses `TEAMTYPEV_BINARY`, or else the repo's `target/debug/teamtypev`. */
suite("Starting TeamTypeV", () => {
    test("the Share and Join commands exist", async () => {
        await vscode.extensions.getExtension("SichangHe.teamtypev")!.activate()
        const commands = await vscode.commands.getCommands(true)
        for (const command of ["teamtypev.share", "teamtypev.join", "teamtypev.restart", "teamtypev.showCursors"]) {
            assert.ok(commands.includes(command), command)
        }
    })

    test("a file opened after TeamTypeV started is shared, although an earlier file found it not running", async function () {
        this.timeout(60000)
        const root = fs.mkdtempSync(path.join(os.tmpdir(), "teamtypev-start-"))
        const [early, late] = ["early.txt", "late.txt"].map((name) => path.join(root, name))
        const bin = process.env.TEAMTYPEV_BINARY ?? path.resolve(__dirname, "../../../target/debug/teamtypev")
        process.env.PATH = `${path.dirname(bin)}${path.delimiter}${process.env.PATH}`
        fs.writeFileSync(early, "early\n")
        fs.writeFileSync(late, "late\n")
        fs.mkdirSync(path.join(root, ".teamtypev"))
        await vscode.extensions.getExtension("SichangHe.teamtypev")!.activate()

        // Choosing "Start in Terminal" in the offer: the command is run here, as the terminal of a test lacks PATH.
        const {showErrorMessage, createTerminal} = vscode.window
        const offers: string[] = []
        let daemon: cp.ChildProcess | undefined
        const window = vscode.window as any
        window.showErrorMessage = async (message: string, ...choices: string[]) => {
            offers.push(message)
            return choices.find((choice) => choice === "Start in Terminal")
        }
        window.createTerminal = ({cwd}: {cwd: string}) => ({
            show: () => {},
            sendText: (command: string) => {
                assert.match(command, /teamtypev share$/)
                const log = fs.openSync(path.join(cwd, ".teamtypev", "start.log"), "w")
                daemon = cp.spawn(bin, ["share", "--no-join-code"], {cwd, stdio: ["ignore", log, log]})
                fs.closeSync(log)
            },
        })
        const deadline = Date.now() + 30000
        const waitFor = async (what: string, check: () => boolean) => {
            while (!check()) {
                assert.ok(Date.now() < deadline, `Timed out waiting for: ${what}`)
                await sleep(100)
            }
        }
        const isSharedTabOf = (file: string) => {
            const uri = vscode.window.activeTextEditor?.document.uri
            return uri?.scheme === "teamtypev" && uri.fsPath === file
        }
        try {
            // No TeamTypeV runs yet: the file opens all the same, and the offer to start it comes.
            await vscode.window.showTextDocument(await vscode.workspace.openTextDocument(early))
            await waitFor("the tab of the earlier file", () => isSharedTabOf(early))
            const editor = vscode.window.activeTextEditor!
            assert.ok(await editor.edit((edit) => edit.insert(new vscode.Position(0, 0), "typed\n")))
            await waitFor("the offer to start TeamTypeV", () => daemon !== undefined)
            assert.deepEqual(offers.length, 1, offers.join())
            // The open tab is shared: the daemon writes what was typed there, without a save.
            await waitFor("the earlier tab's text", () => fs.readFileSync(early, "utf8") === "typed\nearly\n")
            await vscode.window.showTextDocument(await vscode.workspace.openTextDocument(late))
            await waitFor("the shared tab of the later file", () => isSharedTabOf(late))
        } finally {
            Object.assign(window, {showErrorMessage, createTerminal})
            daemon?.kill()
            await vscode.commands.executeCommand("workbench.action.revertAndCloseActiveEditor")
            await vscode.commands.executeCommand("workbench.action.closeAllEditors")
        }
    })
})
