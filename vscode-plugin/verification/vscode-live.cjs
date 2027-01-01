// SPDX-License-Identifier: AGPL-3.0-or-later
// The built plugin in a real VS Code, on a real daemon, with a second person on a second daemon
// (who edits their file on disk). Needs `npm run compile`, TEAMTYPEV_BIN (a built `teamtypev`) and
// VSCODE_BIN (the `code` executable). Without a DISPLAY it runs headless.
// The cases are in `vscode-live-cases.cjs`; between their groups the window is reloaded, or its
// extension host killed.
// TTV_PLUGIN overrides the plugin directory, to replay the cases against an older build.
const fs = require("node:fs")
const os = require("node:os")
const path = require("node:path")
const {spawn} = require("node:child_process")

const bin = process.env.TEAMTYPEV_BIN
if (!bin || !process.env.VSCODE_BIN) throw new Error("Set TEAMTYPEV_BIN to a built teamtypev and VSCODE_BIN to VS Code")
const root = fs.mkdtempSync(path.join(os.tmpdir(), "ttv-live-"))
const [dirA, dirB, link, userData, home, tools] = ["a", "b", "link", "user-data", "home", "bin"].map((name) => path.join(root, name))
const daemons = []
const sleep = (ms) => new Promise((resolve) => setTimeout(resolve, ms))
async function until(what, check) {
    const deadline = Date.now() + 60000
    while (!check()) {
        if (Date.now() > deadline) throw new Error(`Timed out: ${what}`)
        await sleep(100)
    }
}

function daemon(dir, args, env) {
    const log = fs.openSync(`${dir}.log`, "a")
    const child = spawn(bin, args, {cwd: dir, env, stdio: ["ignore", log, log]})
    daemons.push(child)
    return child
}

async function main() {
    for (const dir of [path.join(dirA, ".teamtypev"), path.join(dirB, ".teamtypev"), path.join(userData, "User"), home, tools]) {
        fs.mkdirSync(dir, {recursive: true})
    }
    fs.symlinkSync(dirA, link)
    fs.symlinkSync(path.resolve(bin), path.join(tools, "teamtypev"))
    fs.writeFileSync(path.join(dirA, "file.txt"), "one\ntwo\nthree\n")
    fs.writeFileSync(path.join(dirA, "odd (1) [x]@+=,&!'.txt"), "odd\n")
    fs.writeFileSync(path.join(userData, "User", "settings.json"), JSON.stringify({
        "files.trimTrailingWhitespace": true,
        "files.hotExit": "onExitAndWindowClose",
        "security.workspace.trust.enabled": false,
        "window.restoreWindows": "all",
    }))
    const env = {...process.env, HOME: home, PATH: `${tools}${path.delimiter}${process.env.PATH}`}
    for (const key of ["XDG_CONFIG_HOME", "XDG_DATA_HOME", "XDG_STATE_HOME", "XDG_CACHE_HOME"]) delete env[key]
    const share = () => {
        const child = daemon(dirA, ["share", "--no-join-code", "--show-secret-address"], env)
        fs.writeFileSync(path.join(root, "sharer.pid"), String(child.pid))
    }
    share()
    let address
    await until("the sharing daemon prints its address", () => (address = fs.readFileSync(`${dirA}.log`, "utf8").match(/peer=\S+/)?.[0]))
    // The address is looked up by DNS: asked before the sharer has published it, the "no such name" is cached.
    await sleep(5000)
    fs.writeFileSync(path.join(dirB, ".teamtypev", "config"), address + "\n")
    daemon(dirB, ["join"], env)
    await until("the second daemon has the files", () => fs.existsSync(path.join(dirB, "file.txt")))

    // Installed like any plugin, in an extensions directory of its own: a window for extension
    // development or tests neither keeps its tabs nor their unsaved text across a reload.
    const extensions = path.join(root, "extensions")
    const driver = path.join(extensions, "test.driver-0.0.1")
    fs.mkdirSync(driver, {recursive: true})
    fs.symlinkSync(process.env.TTV_PLUGIN ?? path.resolve(__dirname, ".."), path.join(extensions, "sichanghe.teamtypev-0.0.0"))
    fs.writeFileSync(path.join(driver, "package.json"), JSON.stringify({
        name: "driver", publisher: "test", version: "0.0.1", engines: {vscode: "^1.89.0"},
        main: "./main.js", activationEvents: ["onStartupFinished"],
    }))
    fs.writeFileSync(path.join(driver, "main.js"), `exports.activate = () => void require(${JSON.stringify(path.join(__dirname, "vscode-live-cases.cjs"))}).run()`)

    const results = path.join(root, "results")
    const log = fs.openSync(path.join(root, "vscode.log"), "a")
    const window = spawn(process.env.VSCODE_BIN, [
        link,
        `--user-data-dir=${userData}`,
        `--extensions-dir=${extensions}`,
        "--disable-gpu",
        "--no-sandbox",
        "--skip-welcome",
        ...(process.env.DISPLAY ? [] : ["--ozone-platform=headless"]),
    ], {env: {...env, TTV_ROOT: root}, stdio: ["ignore", log, log]})
    daemons.push(window)
    const read = () => (fs.existsSync(results) ? fs.readFileSync(results, "utf8") : "")
    const deadline = Date.now() + 900000
    const restart = path.join(root, "start-sharer")
    while (!read().includes("end\n") && window.exitCode === null && Date.now() < deadline) {
        // A case stops the sharing daemon and asks for it again with this file.
        if (fs.existsSync(restart)) {
            fs.rmSync(restart)
            share()
        }
        await sleep(500)
    }
    console.log(read())
    if (!read().endsWith("end\n") || read().includes("FAIL")) process.exitCode = 1
}

main()
    .catch((error) => {
        console.error(error)
        process.exitCode = 1
    })
    .finally(() => {
        daemons.forEach((child) => child.kill())
        // A failure may be rare: the logs, journals and files of a failed run stay.
        if (process.env.TTV_KEEP || process.exitCode) console.log(`kept ${root}`)
        // Retried, as the programs that were killed may still be writing there.
        else setTimeout(() => fs.rmSync(root, {recursive: true, force: true, maxRetries: 20}), 1000)
    })
