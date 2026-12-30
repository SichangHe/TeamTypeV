-- SPDX-FileCopyrightText: 2026 TeamTypeV contributors
--
-- SPDX-License-Identifier: AGPL-3.0-or-later

-- Headless tests of the editor side of the daemon-editor protocol, without a daemon.
-- Run from the nvim-plugin directory: nvim --headless -u NONE -l test/run.lua
vim.opt.rtp:prepend(vim.fn.getcwd())
local changetracker = require("teamtypev.changetracker")
local plugin = require("teamtypev")

local failures = 0
local function check(cond, msg)
    if not cond then
        failures = failures + 1
        print("FAIL: " .. msg)
    end
end

local function logical(buf)
    return table.concat(changetracker.get_all_lines_respecting_eol(buf), "\n")
end

local function new_buf(content)
    local buf = vim.api.nvim_create_buf(true, false)
    vim.api.nvim_set_current_buf(buf)
    local lines, eol
    if content == "" then
        lines, eol = { "" }, false
    elseif content:sub(-1) == "\n" then
        lines, eol = vim.split(content:sub(1, -2), "\n", { plain = true }), true
    else
        lines, eol = vim.split(content, "\n", { plain = true }), false
    end
    vim.api.nvim_buf_set_lines(buf, 0, -1, true, lines)
    vim.bo[buf].eol = eol
    return buf
end

-- Reference semantics (the daemon's): positions are (line, char) in characters; lines end at "\n".
local function chars(s)
    return vim.fn.strchars(s)
end
local function offset(text, pos)
    local off = 0
    local lines = vim.split(text, "\n", { plain = true })
    assert(pos.line < #lines and pos.character <= chars(lines[pos.line + 1]), "invalid position")
    for i = 1, pos.line do
        off = off + chars(lines[i]) + 1
    end
    return off + pos.character
end
local function sub_chars(s, from, to) -- 0-based [from, to)
    return vim.fn.strcharpart(s, from, to - from)
end
local function apply(text, op)
    local s, e = offset(text, op.range.start), offset(text, op.range["end"])
    return sub_chars(text, 0, s) .. op.replacement .. sub_chars(text, e, chars(text))
end

local function edit(sl, sc, el, ec, text)
    return {
        range = { start = { line = sl, character = sc }, ["end"] = { line = el, character = ec } },
        replacement = text,
    }
end

-- Track a buffer, collecting emitted deltas.
local function track(buf)
    local emitted = {}
    changetracker.track_changes(buf, changetracker.get_all_lines_respecting_eol(buf), function(d)
        table.insert(emitted, d)
    end)
    return emitted
end

-- 1. apply_delta: results, eol convention, no echo.
local apply_cases = {
    -- content, edit, expected content
    { "a\n", edit(1, 0, 1, 0, "x"), "a\nx" },
    { "a\n", edit(0, 1, 0, 1, "b"), "ab\n" },
    { "a\n", edit(0, 1, 1, 0, ""), "a" },
    { "a\n", edit(0, 0, 1, 0, ""), "" },
    { "a\n", edit(0, 0, 0, 1, ""), "\n" },
    { "a", edit(0, 1, 0, 1, "\n"), "a\n" },
    { "a\n\n", edit(1, 0, 2, 0, ""), "a\n" },
    { "", edit(0, 0, 0, 0, "x\n"), "x\n" },
    { "", edit(0, 0, 0, 0, "\n"), "\n" },
    { "\n", edit(0, 0, 1, 0, ""), "" },
    { "\u{1F600}e\u{301}\n", edit(0, 1, 0, 2, "z"), "\u{1F600}z\u{301}\n" },
    { "\u{65e5}\u{1F600}b\n", edit(0, 2, 0, 3, "\n"), "\u{65e5}\u{1F600}\n\n" },
}
for i, c in ipairs(apply_cases) do
    local buf = new_buf(c[1])
    local emitted = track(buf)
    local ok = changetracker.apply_delta(buf, { c[2] })
    check(ok, "apply case " .. i .. " reported failure")
    check(logical(buf) == c[3], ("apply case %d: expected %q got %q"):format(i, c[3], logical(buf)))
    check(#emitted == 0, "apply case " .. i .. " echoed a delta")
end

-- 2. A delta that cannot be applied leaves the buffer alone, reports failure, and does not
-- stop later local edits from being reported (ignore_edits must not stay set).
do
    local buf = new_buf("ab\ncd\n")
    local emitted = track(buf)
    local bad = {
        { edit(5, 0, 5, 0, "x") },
        { edit(0, 9, 0, 9, "x") },
        { edit(0, 0, 0, 1, "x"), edit(0, 0, 0, 2, "y") }, -- overlapping
        { edit(0, 0, 2, 1, "x") }, -- past the implicit final newline
    }
    for i, delta in ipairs(bad) do
        local ok, reason = changetracker.apply_delta(buf, delta)
        check(ok == false and reason ~= nil, "bad delta " .. i .. " must report failure")
        check(logical(buf) == "ab\ncd\n", "bad delta " .. i .. " must not change the buffer")
    end
    vim.api.nvim_buf_set_text(buf, 0, 0, 0, 0, { "z" })
    check(#emitted == 1 and emitted[1][1].replacement == "z", "local edit after failed apply must be reported")
end

-- A changed line is reported alone, also when the whole buffer is compared or rewritten: re-inserting the other
-- lines would delete what others typed there at the same time.
do
    local buf = new_buf("a\nb\nc\nd\n")
    local at_open = changetracker.get_all_lines_respecting_eol(buf)
    vim.api.nvim_buf_set_lines(buf, 1, 1, true, { "typed before the answer to open" })
    local emitted = {}
    changetracker.track_changes(buf, at_open, function(delta)
        table.insert(emitted, delta[1])
    end)
    check(
        #emitted == 1 and vim.deep_equal(emitted[1], edit(1, 0, 1, 0, "typed before the answer to open\n")),
        "early line: " .. vim.inspect(emitted)
    )
    vim.api.nvim_buf_set_lines(buf, 0, -1, true, { "a", "b", "new", "c", "d" })
    check(#emitted == 2 and emitted[2].range["end"].line <= 3, "rewritten buffer: " .. vim.inspect(emitted[2]))
    vim.api.nvim_buf_set_lines(buf, 0, -1, true, { "a", "b", "c", "d" })
    check(
        #emitted == 3 and vim.deep_equal(emitted[3], edit(2, 0, 3, 0, "")),
        "line removed by a rewrite: " .. vim.inspect(emitted[3])
    )
end

-- 3. Random local edits: emitted deltas folded over the initial text equal the buffer.
do
    local pieces = { "a", "b", " ", "\u{e9}", "\u{65e5}", "\u{1F600}", "e\u{301}", "\n", "\n" }
    local cmds =
        { "dd", "x", "p", "P", "u", "ddp", "J", "yyp", "ggdG", "Gdd", "ggdd", "dG", "oab\27", "Ox\27", "A\u{e9}\27" }
    math.randomseed(12345)
    local failed
    for seed = 1, 300 do
        math.randomseed(seed)
        local t = {}
        for _ = 1, math.random(0, 8) do
            t[#t + 1] = pieces[math.random(#pieces)]
        end
        local init = table.concat(t)
        local buf = new_buf(init)
        local emitted = track(buf)
        local text = logical(buf)
        for step = 1, 8 do
            for k = #emitted, 1, -1 do
                emitted[k] = nil
            end
            local before = logical(buf)
            local what
            if math.random(3) == 1 then
                what = "normal"
                local cmd = cmds[math.random(#cmds)]
                vim.api.nvim_win_set_cursor(0, { 1, 0 })
                pcall(vim.cmd, "silent normal! " .. cmd)
            else
                what = "set_lines"
                local n = vim.api.nvim_buf_line_count(buf)
                local a = math.random(0, n)
                local b = math.random(a, n)
                local rep = {}
                for _ = 1, math.random(0, 2) do
                    rep[#rep + 1] = pieces[math.random(#pieces)]:gsub("\n", "")
                end
                vim.api.nvim_buf_set_lines(buf, a, b, true, rep)
            end
            text = before
            local ok = pcall(function()
                for _, d in ipairs(emitted) do
                    check(#d == 1, "one op per delta")
                    text = apply(text, d[1])
                end
            end)
            if not ok or text ~= logical(buf) then
                failed = failed
                    or ("seed %d step %d (%s): folded %q, buffer %q"):format(
                        seed,
                        step,
                        what,
                        tostring(text),
                        logical(buf)
                    )
            end
        end
    end
    check(failed == nil, failed or "")
end

-- CRLF buffers ('fileformat' dos): the daemon's text keeps the CR of every line end.
do
    local buf = new_buf("a\nb\n")
    vim.bo[buf].fileformat = "dos"
    check(logical(buf) == "a\r\nb\r\n", "CRLF buffer content keeps the CRs")
    local emitted = track(buf)
    vim.api.nvim_buf_set_lines(buf, 1, 1, true, { "new" })
    check(#emitted == 1 and apply("a\r\nb\r\n", emitted[1][1]) == "a\r\nnew\r\nb\r\n", "typed line ends in CRLF")
    -- The daemon's diffs start and end between a CR and its LF.
    check(changetracker.apply_delta(buf, { edit(0, 2, 1, 4, "") }), "apply a deletion splitting CRLF")
    check(logical(buf) == "a\r\nb\r\n" and vim.bo[buf].fileformat == "dos", "deleted line, still CRLF")
    check(changetracker.apply_delta(buf, { edit(1, 0, 1, 0, "c\r\n") }), "apply a CRLF insertion")
    check(logical(buf) == "a\r\nc\r\nb\r\n" and vim.api.nvim_buf_line_count(buf) == 3, "one line per CRLF")
    -- A bare LF cannot be shown in a dos buffer.
    check(changetracker.apply_delta(buf, { edit(1, 0, 1, 0, "lf\n") }), "apply a bare LF")
    check(logical(buf) == "a\r\nlf\nc\r\nb\r\n" and vim.bo[buf].fileformat == "unix", "mixed line ends stay exact")

    math.randomseed(7)
    local atoms = { "a", "é", "\r", "\n", "\r\n", "\r\n" }
    local function random_text(max)
        local parts = {}
        for _ = 1, math.random(0, max) do
            parts[#parts + 1] = atoms[math.random(#atoms)]
        end
        return table.concat(parts)
    end
    local function position(text, off)
        local lines = vim.split(sub_chars(text, 0, off), "\n", { plain = true })
        return { line = #lines - 1, character = chars(lines[#lines]) }
    end
    for case = 1, 3000 do
        local lines = {}
        for i = 1, math.random(1, 4) do
            lines[i] = string.rep("x", math.random(0, 2))
        end
        local b = new_buf(table.concat(lines, "\n") .. (case % 2 == 0 and "\n" or ""))
        vim.bo[b].fileformat = "dos"
        local text = logical(b)
        local from = math.random(0, chars(text))
        local to = math.random(from, chars(text))
        local new = random_text(3)
        -- As the daemon sends a replacement: an insertion and a deletion at one place.
        local delta = {
            { range = { start = position(text, from), ["end"] = position(text, from) }, replacement = new },
            { range = { start = position(text, from), ["end"] = position(text, to) }, replacement = "" },
        }
        local expected = sub_chars(text, 0, from) .. new .. sub_chars(text, to, chars(text))
        local ok, reason = changetracker.apply_delta(b, delta)
        if not ok or logical(b) ~= expected then
            check(false, ("CRLF case %d: %q -> %q, got %q %s"):format(case, text, expected, logical(b), reason or ""))
            break
        end
        vim.api.nvim_buf_delete(b, { force = true })
    end
end

-- 4. process_operation_for_editor (revision rules, rejection, closed files).
do
    local sent = {}
    local client = {
        files = {},
        buffers = {},
        connection = {
            send_request = function(_, method, params)
                if method == "edit" then
                    table.insert(sent, { method, params })
                end
            end,
        },
    }
    local buf = new_buf("ab\n")
    vim.api.nvim_buf_set_name(buf, vim.fn.tempname())
    local uri = vim.uri_from_bufnr(buf)
    plugin._internal.track_edits(client, buf, uri, changetracker.get_all_lines_respecting_eol(buf))
    local state = client.files[buf]
    local process = plugin._internal.process_operation_for_editor

    -- own edit: sent with revision = daemon_revision, then editor_revision += 1
    vim.api.nvim_buf_set_text(buf, 0, 0, 0, 0, { "x" })
    check(#sent == 1 and sent[1][2].revision == 0 and state.editor_revision == 1, "own edit sent with daemon revision")

    -- daemon edit with a stale revision is ignored
    process(client, "edit", { uri = uri, revision = 0, delta = { edit(0, 0, 0, 0, "STALE") } })
    check(logical(buf) == "xab\n" and state.daemon_revision == 0, "stale daemon edit must be ignored")

    -- matching revision is applied, daemon_revision += 1, nothing echoed
    process(client, "edit", { uri = uri, revision = 1, delta = { edit(0, 0, 0, 0, "D") } })
    check(logical(buf) == "Dxab\n" and state.daemon_revision == 1 and #sent == 1, "daemon edit applied without echo")

    -- an edit that cannot be applied: empty delta with revision = daemon_revision; editor_revision += 1
    local err_write = vim.api.nvim_err_writeln
    vim.api.nvim_err_writeln = function() end
    process(client, "edit", { uri = uri, revision = 1, delta = { edit(9, 0, 9, 0, "BAD") } })
    vim.api.nvim_err_writeln = err_write
    check(logical(buf) == "Dxab\n", "rejected edit must not change the buffer")
    check(
        #sent == 2 and sent[2][1] == "edit" and #sent[2][2].delta == 0 and sent[2][2].revision == 1,
        "rejected edit must be answered with an empty delta at the daemon revision"
    )
    check(state.editor_revision == 2 and state.daemon_revision == 1, "rejection counts as an own operation only")

    -- local editing still works afterwards
    vim.api.nvim_buf_set_text(buf, 0, 0, 0, 0, { "y" })
    check(#sent == 3 and sent[3][2].revision == 1, "local edit after rejection is sent")

    -- edits for a file with no synced state (not opened yet, or closed) must not raise
    local before = #sent
    local ok = pcall(
        process,
        client,
        "edit",
        { uri = "file:///no/such/file", revision = 0, delta = { edit(0, 0, 0, 0, "q") } }
    )
    check(ok, "edit for an unknown file must not raise")
    client.files[buf] = nil
    ok = pcall(process, client, "edit", { uri = uri, revision = 0, delta = { edit(0, 0, 0, 0, "q") } })
    check(ok and logical(buf) == "yDxab\n" and #sent == before, "edit after close must be dropped")

    -- callbacks of a closed (or reopened) session do not send
    vim.api.nvim_buf_set_text(buf, 0, 0, 0, 0, { "w" })
    check(#sent == before, "edits after close must not be sent")
end

-- 5. The answer to an old `open` (closed and reopened meanwhile) must not start the new session.
do
    local client = { files = {}, buffers = {}, sessions = {}, connection = { send_request = function() end } }
    local buf = new_buf("ab\n")
    vim.api.nvim_buf_set_name(buf, vim.fn.tempname())
    local uri = vim.uri_from_bufnr(buf)
    local lines = changetracker.get_all_lines_respecting_eol(buf)
    local on_answer = plugin._internal.on_open_answer
    local old, new = {}, {}
    table.insert(client.buffers, buf)
    client.sessions[buf] = old
    -- close, then reopen: a new session token, the old answer still to come
    client.sessions[buf] = new
    on_answer(client, buf, uri, lines, old)
    check(client.files[buf] == nil, "answer of an old open must not start the session")
    on_answer(client, buf, uri, lines, new)
    check(client.files[buf] ~= nil, "answer of the current open starts the session")
    client.sessions[buf] = nil
    client.files[buf] = nil
    on_answer(client, buf, uri, lines, new)
    check(client.files[buf] == nil, "answer after close must not start a session")
end

-- 6. Randomized protocol scenarios against a reference state machine of the rules (the model proved in
-- editor_proof): events are local edits, daemon edits with arbitrary revisions (fitting or not), close,
-- reopen, and answers to current and stale open requests, in random order.
do
    local sent
    local client = {
        files = {},
        buffers = {},
        sessions = {},
        connection = {
            send_notification = function() end,
            send_request = function(_, method, params)
                if method == "edit" then
                    table.insert(sent, params)
                end
            end,
        },
    }
    local err_write = vim.api.nvim_err_writeln
    vim.api.nvim_err_writeln = function() end
    local process = plugin._internal.process_operation_for_editor
    local answer = plugin._internal.on_open_answer
    for seed = 1, 200 do
        math.randomseed(seed)
        local buf = new_buf("abc\ndef\n")
        vim.api.nvim_buf_set_name(buf, vim.fn.tempname())
        local uri = vim.uri_from_bufnr(buf)
        client.files, client.sessions, client.buffers = {}, {}, { buf }
        sent = {}
        local o = { live = false, dr = 0, er = 0, sent = 0, n_failures = 0 } -- oracle
        local tokens, pending = {}, nil
        local function snapshot()
            return changetracker.get_all_lines_respecting_eol(buf)
        end
        local function open()
            local tok = {}
            client.sessions[buf] = tok
            tokens[#tokens + 1] = tok
            pending = tok
            o.live, o.gave_up = false, false
            client.files[buf] = nil
        end
        local function close()
            client.files[buf] = nil
            client.sessions[buf] = nil
            pending, o.live = nil, false
        end
        open()
        for step = 1, 40 do
            local kind = math.random(1, 7)
            local ctx = "seed " .. seed .. " step " .. step .. " kind " .. kind
            if kind == 1 then -- answer to the current or a stale open
                -- each request is answered at most once
                local ti = math.random(1, math.max(#tokens, 1))
                local tok = table.remove(tokens, ti) or {}
                answer(client, buf, uri, snapshot(), tok)
                if tok == pending and pending ~= nil then
                    o = { live = true, dr = 0, er = 0, sent = #sent, n_failures = 0 }
                    pending = nil
                end
            elseif kind == 2 then
                close()
            elseif kind == 3 then
                if client.sessions[buf] == nil or math.random(1, 2) == 1 then
                    open()
                end
            elseif kind == 4 then -- local edit
                local n = #sent
                vim.api.nvim_buf_set_text(buf, 0, 0, 0, 0, { "x" })
                if o.live then
                    check(
                        #sent == n + 1 and sent[#sent].revision == o.dr and #sent[#sent].delta == 1,
                        ctx .. " local edit sent"
                    )
                    o.er = o.er + 1
                else
                    check(#sent == n, ctx .. " local edit outside a session must not be sent")
                end
            else -- daemon edit
                local revs = { o.er, o.er, o.er - 1, o.er + 1, 0 }
                local rev = revs[math.random(1, #revs)]
                local fits = math.random(1, 3) > 1
                local d = fits and edit(0, 0, 0, 0, "D") or edit(40, 0, 40, 0, "BAD")
                local before, n = logical(buf), #sent
                process(client, "edit", { uri = uri, revision = rev, delta = { d } })
                if o.live and rev == o.er then
                    if fits then
                        check(logical(buf) == "D" .. before and #sent == n, ctx .. " daemon edit applied")
                        o.dr, o.n_failures = o.dr + 1, 0
                    elseif o.n_failures == 2 then
                        check(#sent == n, ctx .. " the third failure in a row ends the session")
                        o.live, o.gave_up = false, true
                    else
                        check(logical(buf) == before, ctx .. " rejected edit changes nothing")
                        check(
                            #sent == n + 1 and #sent[#sent].delta == 0 and sent[#sent].revision == o.dr,
                            ctx .. " rejection answered with an empty delta at the daemon revision"
                        )
                        o.er, o.n_failures = o.er + 1, o.n_failures + 1
                    end
                else
                    check(logical(buf) == before and #sent == n, ctx .. " stale or sessionless edit ignored")
                end
            end
            if o.live then
                local st = client.files[buf]
                check(st ~= nil and st.daemon_revision == o.dr and st.editor_revision == o.er, ctx .. " revisions")
            else
                check(o.gave_up or client.files[buf] == nil, ctx .. " no session state")
            end
        end
    end
    vim.api.nvim_err_writeln = err_write
end

-- Disconnect, edit across a failed retry, then receive a concurrent insertion.
do
    local transport = require("teamtypev.connection")
    local original, defer = transport.connect, vim.defer_fn
    local handlers, retry
    local requests = {}
    vim.defer_fn = function(fn)
        retry = fn
    end
    transport.connect = function(_, _, dispatchers)
        handlers = dispatchers
        return {
            send_request = function(_, method, params, reply)
                if method ~= "cursor" then
                    table.insert(requests, { method, params, reply })
                end
            end,
        }
    end
    plugin.config("offline", { cmd = {}, root_markers = {} })
    local buf = new_buf("ab\n")
    vim.api.nvim_buf_set_name(buf, vim.fn.tempname())
    local uri = vim.uri_from_bufnr(buf)
    local client = { name = "offline", files = {}, buffers = { buf }, sessions = {}, waiting = {} }
    plugin._internal.connect(client)
    plugin._internal.track_edits(client, buf, uri, changetracker.get_all_lines_respecting_eol(buf))
    local function drop()
        retry = nil
        handlers.on_exit(0)
        assert(vim.wait(500, function()
            return retry ~= nil
        end))
    end
    drop()
    vim.api.nvim_buf_set_text(buf, 0, 0, 0, 0, { "x" })
    check(vim.bo[buf].modified and #requests == 0, "offline edit stays unsaved")
    retry()
    drop()
    retry()
    requests[2][3]()
    check(requests[3][1] == "open" and requests[3][2].content == "ab\n", "open from original base")
    vim.api.nvim_buf_set_text(buf, 0, 3, 0, 3, { "y" })
    requests[3][3]()
    check(
        #requests == 5 and requests[4][2].delta[1].replacement == "x" and requests[5][2].delta[1].replacement == "y",
        "replay offline edits in order"
    )
    requests[4][3]()
    requests[5][3]()
    handlers.notification("edit", { uri = uri, revision = 2, delta = { edit(0, 2, 0, 2, "!") } })
    check(logical(buf) == "xa!by\n" and not vim.bo[buf].modified, "merge without echo")
    vim.api.nvim_buf_set_text(buf, 0, 0, 0, 0, { "?" })
    check(vim.bo[buf].modified, "protect edits before disconnect detection")
    vim.api.nvim_buf_set_text(buf, 0, 1, 0, 1, { "." })
    requests[#requests - 1][3]()
    drop()
    local n_requests = #requests
    retry()
    requests[n_requests + 1][3]()
    local open = requests[n_requests + 2]
    check(open[1] == "open" and open[2].content == "?xa!by\n", "reopen from the last confirmed text")
    open[3]()
    local again = requests[n_requests + 3]
    check(#requests == n_requests + 3 and again[2].delta[1].replacement == ".", "send only the unanswered edit again")
    check(logical(buf) == "?.xa!by\n" and vim.bo[buf].modified, "keep unanswered text in the buffer")
    again[3]()
    check(not vim.bo[buf].modified, "clean once the edit is answered")
    transport.connect, vim.defer_fn = original, defer
end

-- Delay both replies so a first save races the initial open even on a tiny file.
do
    local transport = require("teamtypev.connection")
    local original = transport.connect
    local requests = {}
    transport.connect = function()
        return {
            send_notification = function() end,
            send_request = function(_, method, params, reply, reject)
                if method ~= "cursor" then
                    table.insert(requests, { method, params, reply, reject })
                end
            end,
        }
    end
    local path = vim.fn.tempname()
    plugin.config("opening", {
        cmd = {},
        root_dir = function(_, start)
            start(vim.fn.fnamemodify(path, ":h"))
        end,
    })
    plugin.enable("opening")
    vim.cmd("edit! " .. vim.fn.fnameescape(path))
    vim.api.nvim_buf_set_lines(0, 0, -1, true, { "first", "second" })
    vim.cmd("silent write")
    check(vim.fn.getfsize(path) == 0 and vim.bo.modified, "initial save waits for daemon ownership")
    requests[1][3]()
    check(requests[2][2].content == "", "new file opens with zero bytes")
    requests[2][3]()
    check(#requests == 3 and requests[3][1] == "edit", "send initial edits only once")
    check(requests[3][2].delta[1].replacement == "first\nsecond\n", "send buffered text with final newline")
    requests[3][3]()
    check(not vim.bo.modified, "acknowledged first edit is clean")
    vim.cmd("bwipeout!")
    vim.cmd("edit! " .. vim.fn.fnameescape(path))
    requests[4][4]()
    vim.cmd("normal! ilocal")
    vim.cmd("silent write")
    check(vim.fn.readfile(path)[1] == "local", "failed handshake restores local writes")
    plugin.enable("opening", false)
    vim.cmd("bwipeout!")
    vim.fn.delete(path)
    transport.connect = original
end

-- The daemon is killed before it answers `open`, or was not up: the file is shared once it is, with what was typed.
do
    local transport = require("teamtypev.connection")
    local original, defer = transport.connect, vim.defer_fn
    local handlers, retry
    local requests = {}
    vim.defer_fn = function(fn)
        retry = fn
    end
    transport.connect = function(_, _, dispatchers)
        handlers, requests = dispatchers, {}
        return {
            send_notification = function() end,
            send_request = function(_, method, params, reply)
                if method ~= "cursor" then
                    table.insert(requests, { method = method, params = params, reply = reply })
                end
            end,
        }
    end
    local dir = vim.fn.tempname()
    vim.fn.mkdir(dir, "p")
    dir = vim.fn.resolve(dir)
    plugin.config("killed", {
        cmd = {},
        root_dir = function(_, start)
            start(dir)
        end,
    })
    plugin.enable("killed")
    local function edit_file(name, text)
        if text then
            vim.fn.writefile({ text }, dir .. "/" .. name)
        end
        vim.cmd("silent edit " .. vim.fn.fnameescape(dir .. "/" .. name))
        return vim.api.nvim_get_current_buf()
    end
    local function type_at_start(buf, text)
        vim.api.nvim_buf_set_text(buf, 0, 0, 0, 0, { text })
    end
    local function kill()
        retry = nil
        handlers.on_exit(0)
        check(
            vim.wait(500, function()
                return retry ~= nil
            end),
            "tries to connect again"
        )
    end
    -- Answers all requests; returns the content that each file was opened with, and the texts sent as edits.
    local function answer()
        local opened, sent = {}, {}
        local i = 1
        while requests[i] do
            local request = requests[i]
            local name = request.params.uri and vim.fs.basename(request.params.uri)
            if request.method == "open" then
                check(opened[name] == nil, "opened once: " .. name)
                opened[name] = request.params.content
            elseif request.method == "edit" then
                sent[name] = (sent[name] or "") .. request.params.delta[1].replacement
            end
            request.reply("success")
            i = i + 1
        end
        requests = {}
        return opened, sent
    end

    vim.o.hidden = true
    local shared = edit_file("shared", "one")
    answer()
    local killed = edit_file("killed", "two")
    requests[1].reply("success")
    check(requests[2].method == "open", "asked to open")
    type_at_start(killed, "a")
    kill()
    type_at_start(killed, "b")
    type_at_start(shared, "c")
    local late = edit_file("late", "three")
    type_at_start(late, "d")
    local saved = edit_file("saved", "four")
    type_at_start(saved, "e")
    vim.cmd("silent write")
    check(vim.fn.readfile(dir .. "/saved")[1] == "efour", "a waiting file is written")
    type_at_start(saved, "f")
    vim.cmd("bwipeout! " .. edit_file("gone", "five"))
    check(plugin.status() == "TeamTypeV: offline", "status while files wait")
    retry()
    kill()
    retry()
    local opened, sent = answer()
    check(
        vim.deep_equal(opened, { shared = "one\n", killed = "two\n", late = "three\n", saved = "efour\n" }),
        "opened with the text of the file: " .. vim.inspect(opened)
    )
    check(
        vim.deep_equal(sent, { shared = "c", killed = "ba", late = "d", saved = "f" }),
        "sent what was typed since: " .. vim.inspect(sent)
    )
    check(logical(killed) == "batwo\n" and not vim.bo[killed].modified, "in step after the reconnect")
    type_at_start(killed, "g")
    local _, again = answer()
    check(vim.deep_equal(again, { killed = "g" }), "shared as usual then")
    local before = vim.fn.readfile(dir .. "/killed")[1]
    vim.cmd("silent buffer " .. killed .. " | silent write")
    check(vim.fn.readfile(dir .. "/killed")[1] == before, "the daemon writes it then")
    for _, buf in ipairs({ shared, killed, late, saved }) do
        vim.cmd("bwipeout! " .. buf)
    end

    -- No daemon at all when the first files are opened.
    plugin.enable("killed", false)
    plugin.config("none", {
        cmd = {},
        root_dir = function(_, start)
            start(dir .. "/none")
        end,
    })
    plugin.enable("none")
    local first = edit_file("first", "six")
    kill()
    type_at_start(first, "h")
    vim.cmd("silent edit!")
    type_at_start(first, "i")
    local empty = edit_file("empty")
    type_at_start(empty, "j")
    vim.cmd("silent write")
    local on_disk = io.open(dir .. "/empty", "rb"):read("*a")
    retry()
    opened, sent = answer()
    check(
        vim.deep_equal(opened, { first = "six\n", empty = on_disk }),
        "shared once a daemon runs: " .. vim.inspect(opened) .. vim.inspect(on_disk)
    )
    check(sent.first == "i", "with what was typed: " .. vim.inspect(sent))
    plugin.enable("none", false)
    vim.cmd("bwipeout! " .. first .. " | bwipeout! " .. empty)
    vim.fn.delete(dir, "rf")
    transport.connect, vim.defer_fn = original, defer
end

-- Writing a shared buffer to another path, and renaming it.
do
    local transport = require("teamtypev.connection")
    local original = transport.connect
    local sent = {}
    local function record(_, method, params, reply)
        if method ~= "cursor" then
            table.insert(sent, { method = method, params = params })
        end
        if reply then
            reply("success")
        end
    end
    transport.connect = function()
        return { send_notification = record, send_request = record }
    end
    local dir = vim.fn.tempname()
    vim.fn.mkdir(dir, "p")
    local function path(name)
        return dir .. "/" .. name
    end
    local function read(name)
        return vim.fn.filereadable(path(name)) == 1 and table.concat(vim.fn.readfile(path(name)), "|")
    end
    local function last(method)
        for i = #sent, 1, -1 do
            if sent[i].method == method then
                return sent[i].params
            end
        end
    end
    local function opened(name)
        return vim.wait(500, function()
            return last("open") ~= nil and last("open").uri == vim.uri_from_fname(path(name))
        end)
    end
    vim.fn.writefile({ "one", "two" }, path("a.txt"))
    plugin.config("rename", {
        cmd = {},
        root_dir = function(_, start)
            start(dir)
        end,
    })
    plugin.enable("rename")
    vim.cmd("edit " .. vim.fn.fnameescape(path("a.txt")))
    vim.cmd("silent write " .. path("copy.txt"))
    check(read("copy.txt") == "one|two", "write to another path writes it")
    vim.cmd("silent 2write! " .. path("copy.txt"))
    check(read("copy.txt") == "two", "write a range to another path")
    vim.cmd("silent write >> " .. path("copy.txt"))
    check(read("copy.txt") == "two|one|two", "append to another path")
    check(not pcall(vim.cmd, "silent write " .. path("copy.txt")), "no overwrite without !")

    local ok, err = pcall(vim.cmd, "silent saveas " .. path("b.txt"))
    check(ok and read("b.txt") == "one|two", "saveas creates the new file: " .. tostring(err))
    check(opened("b.txt"), "saveas opens the new file")
    check(last("close").uri == vim.uri_from_fname(path("a.txt")), "saveas closes the old file")
    local n = #sent
    vim.api.nvim_buf_set_text(0, 0, 0, 0, 0, { "x" })
    local function on_change_on_disk(buf)
        vim.v.fcs_choice = ""
        vim.api.nvim_exec_autocmds("FileChangedShell", { buffer = buf })
        return vim.v.fcs_choice
    end
    check(on_change_on_disk(vim.api.nvim_get_current_buf()) == "", "a shared file changing on disk is silent")
    local other = vim.fn.bufadd(path("unshared"))
    check(on_change_on_disk(other) == "ask", "other files keep Neovim's change warning")
    vim.api.nvim_buf_delete(other, { force = true })
    check(#sent == n + 1 and last("edit").uri == vim.uri_from_fname(path("b.txt")), "typing edits the new file, once")

    vim.cmd("file " .. vim.fn.fnameescape(path("c.txt")))
    check(opened("c.txt") and read("c.txt") == "xone|two", "a renamed buffer is shared under its new name")

    local outside = vim.fn.tempname()
    plugin.enable("rename", false)
    vim.cmd("file " .. vim.fn.fnameescape(outside))
    vim.wait(50)
    check(vim.api.nvim_get_option_value("autoread", { scope = "local" }) == nil, "autoread is as before")
    vim.cmd("silent write")
    check(vim.fn.readfile(outside)[1] == "xone", "a buffer renamed out of sharing writes normally")
    vim.fn.delete(outside)

    vim.cmd("bwipeout!")
    vim.fn.delete(dir, "rf")
    transport.connect = original
end

-- A cursor at the end of a line is drawn on its last character, also in a buffer that is not current.
do
    local buf = new_buf("sentence.\n")
    vim.api.nvim_buf_set_name(buf, vim.fn.tempname())
    new_buf("")
    local position = { line = 0, character = 9 }
    require("teamtypev.cursor").set_cursor(
        vim.uri_from_bufnr(buf),
        "ana",
        "Ana",
        { { start = position, ["end"] = position } }
    )
    local mark = vim.api.nvim_buf_get_extmarks(buf, -1, 0, -1, { details = true })[1]
    check(
        mark and mark[3] == 8 and mark[4].end_col == 9,
        "cursor at a line end in another buffer: " .. vim.inspect(mark)
    )
end

-- A wiped buffer that showed someone's cursor does not break their later cursors.
do
    local cursor = require("teamtypev.cursor")
    local path = vim.fn.tempname()
    vim.fn.writefile({ "abc" }, path)
    vim.cmd("edit " .. vim.fn.fnameescape(path))
    local uri = vim.uri_from_fname(path)
    local ranges = { { start = { line = 0, character = 1 }, ["end"] = { line = 0, character = 1 } } }
    cursor.set_cursor(uri, "bob", "Bob", ranges)
    vim.cmd("enew | bwipeout! #")
    local ok, err = pcall(cursor.set_cursor, uri, "bob", "Bob", ranges)
    check(ok, "cursor after bwipeout: " .. tostring(err))
    vim.fn.delete(path)
end

-- A buffer that cannot be modified still follows the shared file, and an edit that never applies
-- does not start an endless exchange with the daemon.
do
    local sent = {}
    local function record(_, method, params)
        if method ~= "cursor" then
            table.insert(sent, { method, params })
        end
    end
    local client = { files = {}, buffers = {}, connection = { send_request = record, send_notification = record } }
    local buf = new_buf("ab\n")
    vim.api.nvim_buf_set_name(buf, vim.fn.tempname())
    local uri = vim.uri_from_bufnr(buf)
    plugin._internal.track_edits(client, buf, uri, changetracker.get_all_lines_respecting_eol(buf))
    local state = client.files[buf]
    local function remote(line, text)
        plugin._internal.process_operation_for_editor(
            client,
            "edit",
            { uri = uri, revision = state.editor_revision, delta = { edit(line, 0, line, 0, text) } }
        )
    end
    vim.bo[buf].modifiable = false
    remote(0, "R")
    check(logical(buf) == "Rab\n" and not vim.bo[buf].modifiable, "nomodifiable buffer follows remote edits")
    check(#sent == 0, "and sends nothing back")
    vim.bo[buf].modifiable = true
    for _ = 1, 6 do
        remote(9, "BAD")
    end
    local methods = vim.tbl_map(function(s)
        return s[1]
    end, sent)
    check(table.concat(methods, " ") == "edit edit close", "gives up: " .. table.concat(methods, " "))
end

-- The daemon answers an `edit` with an error and forgets the file: reopen it, keeping what was typed.
do
    local requests = {}
    local client = {
        files = {},
        buffers = {},
        connection = {
            send_request = function(_, method, params, ok, err)
                if method ~= "cursor" then
                    table.insert(requests, { method = method, params = params, ok = ok, err = err })
                end
            end,
            send_notification = function(_, method)
                table.insert(requests, { method = method })
            end,
        },
    }
    local buf = new_buf("ab\n")
    vim.api.nvim_buf_set_name(buf, vim.fn.tempname())
    local uri = vim.uri_from_bufnr(buf)
    plugin._internal.track_edits(client, buf, uri, changetracker.get_all_lines_respecting_eol(buf))
    local function type_text(text)
        vim.api.nvim_buf_set_text(buf, 0, 0, 0, 0, { text })
    end
    local rejection = { message = "Invalid edit" }
    type_text("1")
    requests[1].ok()
    type_text("2")
    type_text("3")
    requests[2].err(rejection)
    requests[3].err(rejection)
    check(#requests == 4 and requests[4].method == "open", "reopen once")
    check(requests[4].params.content == "1ab\n", "from the last text the daemon acknowledged")
    type_text("4")
    check(#requests == 4, "typing during the reopen waits")
    requests[4].ok()
    local text = "1ab\n"
    for i = 5, #requests do
        check(requests[i].params.revision == 0, "replayed at daemon revision 0")
        text = apply(text, requests[i].params.delta[1])
    end
    check(text == "4321ab\n" and logical(buf) == text, "no typed text lost: " .. text)
    local n = #requests
    requests[5].err(rejection)
    requests[6].err(rejection)
    type_text("5")
    check(#requests == n + 1 and requests[n + 1].method == "close", "rejected again: stop sharing")
    check(logical(buf) == "54321ab\n" and vim.bo[buf].modified, "the text stays, marked unsaved")
end

-- A change of line ends by option reaches the daemon at once, not with the next typed text.
do
    local buf = new_buf("a\nb\n")
    local emitted = track(buf)
    local text = "a\nb\n"
    local function sent()
        for _, delta in ipairs(emitted) do
            text = apply(text, delta[1])
        end
        emitted[1], emitted[2] = nil, nil
        return text
    end
    vim.cmd("setlocal fileformat=dos")
    check(sent() == "a\r\nb\r\n", "fileformat=dos sent: " .. vim.inspect(text))
    vim.cmd("setlocal noendofline")
    check(sent() == "a\r\nb", "noendofline sent: " .. vim.inspect(text))
    new_buf("other\n")
    vim.bo[buf].fileformat = "unix"
    check(sent() == "a\nb", "option set from another buffer sent: " .. vim.inspect(text))
    vim.cmd("setlocal fileformat=dos")
    check(#emitted == 0, "options of an untracked buffer send nothing")
end

-- One edit of the daemon with thousands of parts, as when another re-indents a file.
do
    local lines, delta = {}, {}
    for i = 1, 5000 do
        lines[i] = ("line %05d of some ordinary text"):format(i)
        delta[i] = edit(i - 1, 0, i - 1, 0, "  ")
    end
    local buf = new_buf(table.concat(lines, "\n") .. "\n")
    local emitted = track(buf)
    local start = os.time()
    check(changetracker.apply_delta(buf, delta), "apply many changes")
    check(os.time() - start < 20, "many changes are applied quickly")
    check(#emitted == 0, "many changes are not echoed")
    vim.api.nvim_buf_set_text(buf, 0, 0, 0, 0, { "x" })
    check(
        #emitted == 1 and emitted[1][1].range.start.line == 0 and emitted[1][1].replacement == "x",
        "typing after them"
    )
end

-- What a person sees of others' edits: in a file behind a symlinked folder whose name has characters that
-- the daemon and Neovim encode differently, and after the file is loaded again. Neovim never saves it.
do
    local transport = require("teamtypev.connection")
    local original = transport.connect
    local handlers, sent = nil, {}
    local function record(_, method, params, reply)
        if method ~= "cursor" then
            table.insert(sent, { method = method, params = params })
        end
        if reply then
            reply("success")
        end
    end
    transport.connect = function(_, _, dispatchers)
        handlers = dispatchers
        return { send_notification = record, send_request = record }
    end
    local root = vim.fn.resolve(vim.fn.tempname())
    vim.fn.mkdir(root .. "/real", "p")
    assert((vim.uv or vim.loop).fs_symlink(root .. "/real", root .. "/link"))
    local name = "a (1) [x]@+=,&!' é.txt"
    vim.fn.writefile({ "one" }, root .. "/real/" .. name)
    -- The daemon names the file in the resolved folder, and encodes only these characters.
    local daemon_uri = "file://"
        .. (root .. "/real/" .. name):gsub("[%z\1- \"#<>?`{}%%\127-\255]", function(c)
            return ("%%%02X"):format(c:byte())
        end)
    plugin.config("seen", {
        cmd = {},
        root_dir = function(_, start)
            start(root .. "/link")
        end,
    })
    plugin.enable("seen")
    vim.cmd("edit " .. vim.fn.fnameescape(root .. "/link/" .. name))
    local function theirs(revision, text)
        handlers.notification("edit", { uri = daemon_uri, revision = revision, delta = { edit(0, 0, 0, 0, text) } })
        vim.wait(500, function()
            return vim.startswith(vim.api.nvim_get_current_line(), text)
        end)
    end
    theirs(0, "theirs ")
    check(vim.api.nvim_get_current_line() == "theirs one", "others' edit arrives: " .. vim.api.nvim_get_current_line())
    local saves = vim.tbl_filter(function(message)
        return message.method == "save"
    end, sent)
    check(#saves == 0 and vim.fn.readfile(root .. "/real/" .. name)[1] == "one", "Neovim does not save by itself")

    sent = {}
    vim.cmd("silent edit!")
    local line = vim.api.nvim_get_current_line()
    theirs(0, "again ")
    check(vim.api.nvim_get_current_line() == "again " .. line, "others' edit arrives after a reload")
    sent = {}
    vim.api.nvim_buf_set_text(0, 0, 0, 0, 0, { "x" })
    check(#sent == 1 and sent[1].method == "edit", "typing is sent once after a reload")

    plugin.enable("seen", false)
    vim.cmd("bwipeout!")
    vim.fn.delete(root, "rf")
    transport.connect = original
end

if failures > 0 then
    print(failures .. " check(s) failed")
    vim.cmd("cquit 1")
end
print("ok")
vim.cmd("qa!")
