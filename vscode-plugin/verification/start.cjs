// SPDX-License-Identifier: AGPL-3.0-or-later
// Tests of the REAL functions of src/start.ts that decide what the Share and Join commands run.
const assert = require("node:assert/strict")
const path = require("node:path")
const {loadReal} = require("./real.cjs")

const {fns} = loadReal(
    ["resolveCommand", "parseJoinCode", "shellQuote", "restartArguments"],
    {path},
    path.join(__dirname, "../src/start.ts"),
)
const same = (actual, expected) => assert.deepEqual(JSON.parse(JSON.stringify(actual)), expected)

// The program: PATH wins; the installer's directory is the fallback; other commands are left alone.
const files = new Set(["/usr/bin/teamtypev", "/users/ann/.local/bin/teamtypev"])
const isFile = file => files.has(file)
same(fns.resolveCommand(["teamtypev", "client"], "/bin:/usr/bin", "/users/ann", isFile), ["teamtypev", "client"])
same(fns.resolveCommand(["teamtypev", "client"], "/bin::/opt", "/users/ann", isFile), ["/users/ann/.local/bin/teamtypev", "client"])
same(fns.resolveCommand(["teamtypev", "client"], "", "/users/ann", isFile), ["/users/ann/.local/bin/teamtypev", "client"])
same(fns.resolveCommand(["teamtypev", "client"], "/bin", "/users/bo", isFile), ["teamtypev", "client"])
same(fns.resolveCommand(["/opt/teamtypev", "client"], "/bin", "/users/ann", isFile), ["/opt/teamtypev", "client"])
same(fns.resolveCommand(["other", "client"], "/bin", "/users/ann", isFile), ["other", "client"])

// Join codes: typed, pasted with spaces, or pasted as the whole command; nothing a shell would interpret.
assert.equal(fns.parseJoinCode("5-paragraph-bedlamp"), "5-paragraph-bedlamp")
assert.equal(fns.parseJoinCode("  12-a-b \n"), "12-a-b")
assert.equal(fns.parseJoinCode("teamtypev join 5-paragraph-bedlamp"), "5-paragraph-bedlamp")
for (const bad of ["", "paragraph-bedlamp", "5", "5-", "5-a b", "5-a;rm -rf x", "5-a$(x)", "5-a`x`", "5-a'b", "--init", "5--a"]) {
    assert.equal(fns.parseJoinCode(bad), undefined, bad)
}

// Words of the terminal command: plain ones stay readable, the rest are quoted whole.
assert.equal(fns.shellQuote("/users/ann/.local/bin/teamtypev"), "/users/ann/.local/bin/teamtypev")
assert.equal(fns.shellQuote("5-paragraph-bedlamp"), "5-paragraph-bedlamp")
assert.equal(fns.shellQuote("/users/ann lee/bin/teamtypev"), "'/users/ann lee/bin/teamtypev'")
assert.equal(fns.shellQuote("it's"), "'it'\\''s'")
assert.equal(fns.shellQuote("$(x);y"), "'$(x);y'")
assert.equal(fns.shellQuote(""), "''")

same(fns.restartArguments(true), ["join"])
same(fns.restartArguments(false), ["share"])
console.log("start: ok")
