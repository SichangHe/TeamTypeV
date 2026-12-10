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

        // No TeamTypeV runs yet: the plugin's connection attempt for this file ends.
        await vscode.window.showTextDocument(await vscode.workspace.openTextDocument(early))
        await sleep(3000)
        assert.equal(vscode.window.activeTextEditor?.document.uri.scheme, "file")

        const log = fs.openSync(path.join(root, ".teamtypev", "start.log"), "w")
        const daemon = cp.spawn(bin, ["share", "--no-join-code"], {cwd: root, stdio: ["ignore", log, log]})
        fs.closeSync(log)
        try {
            const deadline = Date.now() + 30000
            const waitFor = async (what: string, check: () => boolean) => {
                while (!check()) {
                    assert.ok(Date.now() < deadline, `Timed out waiting for: ${what}`)
                    await sleep(100)
                }
            }
            await waitFor("the daemon's socket", () => fs.existsSync(path.join(root, ".teamtypev", "socket")))
            await vscode.window.showTextDocument(await vscode.workspace.openTextDocument(late))
            await waitFor("the shared tab of the later file", () => {
                const uri = vscode.window.activeTextEditor?.document.uri
                return uri?.scheme === "teamtypev" && uri.fsPath === late
            })
        } finally {
            daemon.kill()
            await vscode.commands.executeCommand("workbench.action.closeAllEditors")
        }
    })
})
