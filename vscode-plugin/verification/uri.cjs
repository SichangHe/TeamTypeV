// SPDX-License-Identifier: AGPL-3.0-or-later
// The URI the plugin looks its state up by is the same for VS Code's spelling of a path and for the
// daemon's (the `url` crate over the resolved shared directory). EXT_FILE overrides extension.ts.
const assert = require("node:assert/strict")
const fs = require("node:fs")
const os = require("node:os")
const path = require("node:path")
const url = require("node:url")
const {loadReal} = require("./real.cjs")

const file = process.env.EXT_FILE ?? path.join(__dirname, "../src/extension.ts")
const {fns: key} = loadReal(["realDirectories", "realDirectory", "fileKey"], {fs, path, url}, path.join(__dirname, "../src/fileKey.ts"))
const {fns} = loadReal(["protocolUri", "fromDaemon"], {fileKey: key.fileKey}, file)
const {fromDaemon} = fns

// VS Code encodes every character outside `A-Za-z0-9-._~/`; the `url` crate only these.
const encode = (p, set) => "file://" + p.replace(set, (c) => [...Buffer.from(c)].map((b) => "%" + b.toString(16).toUpperCase().padStart(2, "0")).join(""))
const vsCodeUri = (p) => encode(p, /[^A-Za-z0-9\-._~/]/gu)
const daemonUri = (p) => encode(p, /[\x00-\x20"#<>?`{}%\x7f-\u{10ffff}]/gu)

const root = fs.realpathSync(fs.mkdtempSync(path.join(os.tmpdir(), "ttv-uri-")))
const real = path.join(root, "real")
fs.mkdirSync(path.join(real, "a (1)"), {recursive: true})
const link = path.join(root, "link")
fs.symlinkSync(real, link)
try {
    const names = ["a (1)/x[2]@+=,&!'.txt", "a (1)/é 字 #?%.txt", "new.txt", "missing/dir.txt"]
    for (const name of names) {
        for (const opened of [real, link]) {
            if (name.startsWith("missing") && opened === link) continue
            const document = {uri: {with: () => ({toString: () => vsCodeUri(path.join(opened, name))})}}
            const incoming = fromDaemon({uri: daemonUri(path.join(real, name))})
            assert.equal(fns.protocolUri(document), incoming.uri, `${name} opened in ${opened}`)
        }
    }
    // A symlinked file is not taken for its target.
    fs.writeFileSync(path.join(real, "target.txt"), "")
    fs.symlinkSync(path.join(real, "target.txt"), path.join(real, "alias.txt"))
    assert.notEqual(key.fileKey(vsCodeUri(path.join(real, "alias.txt"))), key.fileKey(vsCodeUri(path.join(real, "target.txt"))))
    console.log("uri: ok")
} finally {
    fs.rmSync(root, {recursive: true, force: true})
}
