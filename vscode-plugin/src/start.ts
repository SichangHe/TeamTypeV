// SPDX-FileCopyrightText: 2026 Sichang He
//
// SPDX-License-Identifier: AGPL-3.0-or-later

/** Starting TeamTypeV from VS Code: finding the program, the Share and Join commands, and the status bar item. */
import * as vscode from "vscode"
import * as fs from "fs"
import * as os from "os"
import * as path from "path"

/**
 * The command to run for `cmd`. A bare `teamtypev` that `pathVariable` does not have is taken from
 * `~/.local/bin`, where the installer puts it: a VS Code started from a dock or menu often lacks
 * that directory in its PATH.
 */
export function resolveCommand(
    cmd: string[],
    pathVariable: string,
    home: string,
    isFile: (file: string) => boolean,
): string[] {
    if (cmd[0] !== "teamtypev") {
        return cmd
    }
    const inPath = pathVariable.split(path.delimiter).some((dir) => dir !== "" && isFile(path.join(dir, cmd[0])))
    const installed = path.join(home, ".local", "bin", cmd[0])
    return inPath || !isFile(installed) ? cmd : [installed, ...cmd.slice(1)]
}

/** `resolveCommand` for this machine. */
export function resolveLocalCommand(cmd: string[]): string[] {
    return resolveCommand(
        cmd,
        process.env.PATH ?? "",
        os.homedir(),
        (file) => fs.statSync(file, {throwIfNoEntry: false})?.isFile() === true,
    )
}

/**
 * The join code in what a person typed or pasted, which may be the whole `teamtypev join CODE`
 * line. Only digits, letters and dashes pass, so the code is safe to put in a shell command.
 */
export function parseJoinCode(input: string): string | undefined {
    const code = input.trim().replace(/^teamtypev\s+join\s+/, "")
    return /^\d+(-[A-Za-z0-9]+)+$/.test(code) ? code : undefined
}

/** `word` as one word of a POSIX shell command. */
export function shellQuote(word: string): string {
    return /^[A-Za-z0-9_/.:=+-]+$/.test(word) ? word : `'${word.replace(/'/g, `'\\''`)}'`
}

/** What restarts TeamTypeV in a directory: `join` where a join succeeded before, else `share`. */
export function restartArguments(hasJoined: boolean): string[] {
    return hasJoined ? ["join"] : ["share"]
}

/** The `teamtypev` program of the default configuration. */
function program(): string {
    const configs = vscode.workspace
        .getConfiguration("teamtypev")
        .get<{[name: string]: {cmd?: string[]}}>("configs", {})
    return configs["teamtypev"]?.cmd?.[0] ?? "teamtypev"
}

/** Runs `teamtypev` with `args` in a terminal in `directory`, where the person sees its output and answers its questions. */
function runInTerminal(directory: string, args: string[]) {
    const terminal = vscode.window.createTerminal({name: "TeamTypeV", cwd: directory})
    terminal.show()
    terminal.sendText([...resolveLocalCommand([program()]), ...args].map(shellQuote).join(" "))
}

/** The open folder to share or join from; asks which one if several are open, and to open one if none is. */
async function pickFolder(purpose: string): Promise<string | undefined> {
    const folders = vscode.workspace.workspaceFolders ?? []
    if (folders.length === 0) {
        const open = "Open Folder…"
        const choice = await vscode.window.showInformationMessage(
            `TeamTypeV works on a folder. Open ${purpose} first, then run this command again.`,
            open,
        )
        if (choice === open) {
            await vscode.commands.executeCommand("vscode.openFolder")
        }
        return undefined
    }
    const folder = folders.length === 1 ? folders[0] : await vscode.window.showWorkspaceFolderPick()
    return folder?.uri.fsPath
}

const AFTER_START =
    "Files you open from now on are connected. Close and reopen files that were already open. Keep the terminal open: closing it stops TeamTypeV."

/** The command `TeamTypeV: Share This Folder`. */
export async function share() {
    const directory = await pickFolder("the folder to share")
    if (!directory) {
        return
    }
    runInTerminal(directory, ["share"])
    vscode.window.showInformationMessage(
        `TeamTypeV is starting in the terminal. Answer its question there, then send the join code it prints to the other person. ${AFTER_START}`,
    )
}

/** The command `TeamTypeV: Join a Shared Folder…`. */
export async function join() {
    const directory = await pickFolder("an empty folder for the shared files")
    if (!directory) {
        return
    }
    const input = await vscode.window.showInputBox({
        title: "TeamTypeV: Join a Shared Folder",
        prompt: "The join code from the person who shares, such as 5-paragraph-bedlamp. Leave it empty to reconnect this folder to the one it joined last.",
        ignoreFocusOut: true,
        validateInput: (text) =>
            text.trim() === "" || parseJoinCode(text) ? undefined : "A join code looks like 5-paragraph-bedlamp.",
    })
    if (input === undefined) {
        return
    }
    const code = parseJoinCode(input)
    runInTerminal(directory, code ? ["join", code] : ["join"])
    vscode.window.showInformationMessage(
        `TeamTypeV is joining in the terminal. Answer its questions there; the shared files then appear in this folder. ${AFTER_START}`,
    )
}

/** Starts TeamTypeV again in `directory`, in a terminal. */
export function restart(directory: string) {
    runInTerminal(directory, restartArguments(fs.existsSync(path.join(directory, ".teamtypev", "joined"))))
}

/** Tells the person that TeamTypeV does not run in `directory`, and offers to start it. */
export async function offerRestart(directory: string) {
    const start = "Start in Terminal"
    const reload = "Reload Window"
    const choice = await vscode.window.showErrorMessage(
        `TeamTypeV is not running in '${directory}', so files there are not shared now. Start it there with "teamtypev share", or "teamtypev join" in a folder that joined. Then reopen the files; if they stay unconnected, reload the window.`,
        start,
        reload,
    )
    if (choice === start) {
        restart(directory)
    } else if (choice === reload) {
        await vscode.commands.executeCommand("workbench.action.reloadWindow")
    }
}

let status: vscode.StatusBarItem | undefined

/** Shows in the status bar whether the files of `directory` are connected to a running TeamTypeV. */
export function showStatus(connected: boolean, directory: string) {
    status ??= vscode.window.createStatusBarItem(vscode.StatusBarAlignment.Left)
    if (connected) {
        status.text = "$(broadcast) TeamTypeV"
        status.tooltip = `Connected to the TeamTypeV running in ${directory}. Click to list other people's cursors.`
        status.command = "teamtypev.showCursors"
        status.backgroundColor = undefined
    } else {
        status.text = "$(warning) TeamTypeV: not running"
        status.tooltip = `TeamTypeV is not running in ${directory}; files there are not shared now. Click to start it.`
        status.command = {command: "teamtypev.restart", title: "Start TeamTypeV", arguments: [directory]}
        status.backgroundColor = new vscode.ThemeColor("statusBarItem.warningBackground")
    }
    status.show()
}

/** Removes the status bar item. */
export function disposeStatus() {
    status?.dispose()
    status = undefined
}
