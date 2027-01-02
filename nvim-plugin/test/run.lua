-- SPDX-FileCopyrightText: 2026 TeamTypeV contributors
--
-- SPDX-License-Identifier: AGPL-3.0-or-later

-- Headless tests of applying the daemon's edits and of cursors. The session with `teamtypev client` is
-- tested with a real daemon by verification/live/nvim_session.py.
-- Run from the nvim-plugin directory: nvim --headless -u NONE -l test/run.lua
vim.opt.rtp:prepend(vim.fn.getcwd())
local changetracker = require("teamtypev.changetracker")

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
local function sub_chars(s, from, to) -- 0-based [from, to)
    return vim.fn.strcharpart(s, from, to - from)
end

local function edit(sl, sc, el, ec, text)
    return {
        range = { start = { line = sl, character = sc }, ["end"] = { line = el, character = ec } },
        replacement = text,
    }
end

-- 1. apply_delta: results and eol convention.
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
    local ok = changetracker.apply_delta(buf, { c[2] })
    check(ok, "apply case " .. i .. " reported failure")
    check(logical(buf) == c[3], ("apply case %d: expected %q got %q"):format(i, c[3], logical(buf)))
end

-- A patch that replaces what is under the cursor does not leave it inside a character, where typing
-- would split that character.
do
    local buf = new_buf("abcd\n")
    vim.api.nvim_win_set_cursor(0, { 1, 2 })
    check(changetracker.apply_delta(buf, { edit(0, 1, 0, 3, "\u{1F49A}") }), "apply around the cursor")
    local column = vim.api.nvim_win_get_cursor(0)[2]
    check(column == 1, "the cursor is at the start of the character, not at byte " .. column)
end

-- 2. A delta that cannot be applied leaves the buffer alone, reports failure.
do
    local buf = new_buf("ab\ncd\n")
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
end

-- CRLF buffers ('fileformat' dos): the daemon's text keeps the CR of every line end.
do
    local buf = new_buf("a\nb\n")
    vim.bo[buf].fileformat = "dos"
    check(logical(buf) == "a\r\nb\r\n", "CRLF buffer content keeps the CRs")
    vim.api.nvim_buf_set_lines(buf, 1, 1, true, { "new" })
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

-- A selection that reaches an empty line, or is blockwise, is told without an error.
do
    local cursor = require("teamtypev.cursor")
    local told, told_visual
    _G.teamtypev_tell = function()
        vim.api.nvim_exec_autocmds("CursorMoved", { group = "TeamtypevCursor", buffer = 0 })
        told_visual = told
    end
    local function range(from_line, from, to_line, to)
        return { start = { line = from_line, character = from }, ["end"] = { line = to_line, character = to } }
    end
    for _, c in ipairs({
        { "a\n\nb\n", "gg0Vj", { range(0, 0, 1, 0) } },
        { "a\n\nb\n", "ggj0Vk", { range(1, 0, 0, 0) } },
        { "abc\ndef\n", "gg0<C-v>jl", { range(0, 0, 0, 2), range(1, 0, 1, 2) } },
        { "abcdef\n\nx\n", "gg0lll<C-v>jj", nil },
        { "\u{6f22}\u{5b57}\nab\n", "gg0<C-v>jl", nil },
    }) do
        local buf = new_buf(c[1])
        cursor.track_cursor(buf, function(ranges)
            told = ranges
        end)
        told, told_visual = nil, nil
        local keys = vim.api.nvim_replace_termcodes(c[2] .. "<Cmd>lua teamtypev_tell()<CR><Esc>", true, false, true)
        vim.v.errmsg = ""
        vim.api.nvim_feedkeys(keys, "nx", false)
        local what = ("selection %q of %q"):format(c[2], c[1])
        check(vim.v.errmsg == "" and told_visual, what .. ": " .. vim.v.errmsg)
        check(not c[3] or vim.deep_equal(told_visual, c[3]), what .. ": " .. vim.json.encode(told_visual))
        cursor.untrack_cursor(buf)
        vim.cmd("bwipeout!")
    end
end

-- One edit of the daemon with thousands of parts, as when another re-indents a file.
do
    local lines, delta = {}, {}
    for i = 1, 5000 do
        lines[i] = ("line %05d of some ordinary text"):format(i)
        delta[i] = edit(i - 1, 0, i - 1, 0, "  ")
    end
    local buf = new_buf(table.concat(lines, "\n") .. "\n")
    local start = os.time()
    check(changetracker.apply_delta(buf, delta), "apply many changes")
    check(os.time() - start < 20, "many changes are applied quickly")
end

-- A patch that comes between a change and its report, as when another plugin's scheduled callback edits and the
-- patch is queued behind it, is not applied to a text that it was not made for. The change is reported first.
do
    local transport = require("teamtypev.connection")
    local original = transport.connect
    local handlers
    local sent = {}
    transport.connect = function(_, _, dispatchers)
        handlers = dispatchers
        local function record(_, method, params)
            table.insert(sent, { method = method, params = params })
        end
        return { send_notification = record, send_request = record }
    end
    local plugin = require("teamtypev")
    local dir = vim.fn.tempname()
    vim.fn.mkdir(dir, "p")
    vim.fn.writefile({ "one" }, dir .. "/file")
    plugin.config("late", {
        cmd = {},
        root_dir = function(_, start)
            start(dir)
        end,
    })
    plugin.enable("late")
    vim.cmd("silent edit " .. vim.fn.fnameescape(dir .. "/file"))
    local buf = vim.api.nvim_get_current_buf()
    local tab
    for _, message in ipairs(sent) do
        tab = message.method == "open" and message.params.tab or tab
    end
    handlers.notification("opened", { tab = tab })
    sent = {}
    vim.api.nvim_buf_set_text(buf, 0, 0, 0, 0, { "typed " })
    handlers.notification("patch", { tab = tab, turn = 0, delta = { edit(0, 3, 0, 3, "!") } })
    local methods = vim.tbl_map(function(message)
        return message.method
    end, sent)
    check(logical(buf) == "typed one\n", "patch applied over an unreported change: " .. logical(buf))
    check(vim.deep_equal(methods, { "change" }), "the change is reported: " .. vim.inspect(methods))
    -- Made before the daemon had that change: it sends the patch again.
    handlers.notification("patch", { tab = tab, turn = 0, delta = { edit(0, 0, 0, 0, "!") } })
    check(logical(buf) == "typed one\n", "patch of an earlier turn applied: " .. logical(buf))
    -- Another's cursor in a line that only the patch still to come brings is drawn once that is in.
    local at = { line = 1, character = 1 }
    local uri = vim.uri_from_bufnr(buf)
    handlers.notification("cursor", { uri = uri, userid = "eve", ranges = { { start = at, ["end"] = at } } })
    handlers.notification("patch", { tab = tab, turn = 1, delta = { edit(1, 0, 1, 0, "more\n") } })
    local marks = vim.api.nvim_buf_get_extmarks(buf, vim.api.nvim_create_namespace("TeamTypeV"), 0, -1, {})
    check(marks[1] and marks[1][2] == 1 and marks[1][3] == 1, "cursor behind a patch: " .. vim.inspect(marks))
    plugin.enable("late", false)
    vim.cmd("bwipeout!")
    vim.fn.delete(dir, "rf")
    transport.connect = original
end

-- The whole patch handler, at random: whatever the text, the cursors, the mode, the windows and the
-- autocommands of other plugins are, a patch leaves the text it describes, is answered by 1 `applied` and is
-- not reported as typing.
do
    local transport = require("teamtypev.connection")
    local original = transport.connect
    local handlers
    local sent = {}
    transport.connect = function(_, _, dispatchers)
        handlers = dispatchers
        local function record(_, method, params)
            table.insert(sent, { method = method, params = params })
        end
        return { send_notification = record, send_request = record }
    end
    local plugin = require("teamtypev")
    local dir = vim.fn.tempname()
    vim.fn.mkdir(dir, "p")
    plugin.config("random", {
        cmd = {},
        root_dir = function(_, start)
            start(dir)
        end,
    })
    plugin.enable("random")

    local atoms = { "a", "é", " ", "\n", "\n" }
    local function random_text(max)
        local parts = {}
        for _ = 1, math.random(0, max) do
            parts[#parts + 1] = atoms[math.random(#atoms)]
        end
        return table.concat(parts)
    end
    local function position(text, offset)
        local lines = vim.split(sub_chars(text, 0, offset), "\n", { plain = true })
        return { line = #lines - 1, character = chars(lines[#lines]) }
    end
    local function line_starts(text)
        local starts = { 0 }
        for i = 0, chars(text) - 1 do
            if sub_chars(text, i, i + 1) == "\n" then
                starts[#starts + 1] = i + 1
            end
        end
        return starts
    end
    -- A replacement of [from, to) by `new`: of any characters, of whole lines, or of everything.
    local function random_replacement(text)
        local size, kind = chars(text), math.random(5)
        if kind == 1 then
            return 0, size, math.random(2) == 1 and "" or random_text(6)
        elseif kind <= 3 then
            local starts = line_starts(text)
            local from = starts[math.random(#starts)]
            local to = kind == 2 and from or starts[math.random(#starts)]
            local new = random_text(3)
            return math.min(from, to), math.max(from, to), new == "" and "" or new .. "\n"
        end
        local from = math.random(0, size)
        return from, math.random(from, math.min(size, from + 3)), random_text(3)
    end
    local function place_cursors(buf)
        for _, win in ipairs(vim.fn.win_findbuf(buf)) do
            local row = math.random(vim.api.nvim_buf_line_count(buf))
            local line = vim.api.nvim_buf_get_lines(buf, row - 1, row, true)[1]
            local column = math.random(2) == 1 and 0 or math.random(0, #line)
            vim.api.nvim_win_set_cursor(win, { row, column })
        end
    end
    local group = vim.api.nvim_create_augroup("OtherPlugin", {})
    -- What others' plugins might do when an option is set, as applying a patch does.
    local others = {
        function() end,
        function()
            vim.api.nvim_create_autocmd("OptionSet", {
                group = group,
                pattern = "endofline,modifiable,readonly",
                command = "call NoSuchFunction()",
            })
        end,
        function(buf)
            vim.api.nvim_create_autocmd("OptionSet", {
                group = group,
                pattern = "endofline",
                callback = function()
                    vim.api.nvim_buf_set_text(buf, 0, 0, 0, 0, { "other" })
                end,
            })
        end,
    }

    math.randomseed(11)
    local function case(number)
        vim.cmd("silent! only!")
        local content = math.random(4) == 1 and "" or random_text(8)
        local path = dir .. "/" .. number
        local file = assert(io.open(path, "wb"))
        file:write(content)
        file:close()
        sent = {}
        vim.cmd("silent edit! " .. vim.fn.fnameescape(path))
        local buf = vim.api.nvim_get_current_buf()
        local tab
        for _, message in ipairs(sent) do
            tab = message.method == "open" and message.params.tab or tab
        end
        handlers.notification("opened", { tab = tab })
        if math.random(2) == 1 then
            vim.cmd("vsplit")
        end
        local inserting = math.random(2) == 1
        local turn, seen, trace = 0, 0, { ("%q"):format(content) }
        local function steps()
            for _ = 1, 6 do
                if math.random(3) == 1 then
                    local text = logical(buf)
                    local at = position(text, math.random(0, chars(text)))
                    local line = vim.api.nvim_buf_get_lines(buf, at.line, at.line + 1, false)[1]
                    if line then
                        local column = vim.fn.byteidx(line, at.character)
                        vim.api.nvim_buf_set_text(buf, at.line, column, at.line, column, { "t" })
                        vim.wait(0)
                        turn = turn + 1
                        trace[#trace + 1] = "typed " .. vim.inspect(at)
                    end
                end
                place_cursors(buf)
                local text = logical(buf)
                local from, to, new = random_replacement(text)
                local expected = sub_chars(text, 0, from) .. new .. sub_chars(text, to, chars(text))
                local delta = {
                    edit(0, 0, 0, 0, new),
                    edit(0, 0, 0, 0, ""),
                }
                delta[1].range = { start = position(text, from), ["end"] = position(text, from) }
                delta[2].range = { start = position(text, from), ["end"] = position(text, to) }
                local other = math.random(#others)
                trace[#trace + 1] = ("%d..%d -> %q, other %d"):format(from, to, new, other)
                others[other](buf)
                sent = {}
                local ok, err = pcall(handlers.notification, "patch", { tab = tab, turn = turn, delta = delta })
                vim.wait(0)
                vim.api.nvim_clear_autocmds({ group = group })
                seen = seen + 1
                local methods = vim.tbl_map(function(message)
                    return message.method
                end, sent)
                if not ok or logical(buf) ~= expected or not vim.deep_equal(methods, { "applied" }) then
                    return ("expected %q got %q, sent %s, error %s"):format(
                        expected,
                        logical(buf),
                        table.concat(methods, " "),
                        ok and "none" or tostring(err)
                    )
                elseif sent[1].params.seen ~= seen then
                    return "seen " .. sent[1].params.seen
                end
            end
        end
        local wrong
        if inserting then
            _G.teamtypev_case = function()
                assert(vim.api.nvim_get_mode().mode == "i")
                local _, result = pcall(steps)
                wrong = result
            end
            local keys = vim.api.nvim_replace_termcodes("i<Cmd>lua teamtypev_case()<CR><Esc>", true, false, true)
            vim.api.nvim_feedkeys(keys, "nx", false)
        else
            wrong = steps()
        end
        if wrong then
            return ("case %d%s: %s: %s"):format(
                number,
                inserting and ", insert mode" or "",
                table.concat(trace, "; "),
                wrong
            )
        end
        vim.cmd("silent! only! | bwipeout!")
    end
    for number = 1, 400 do
        local ok, wrong = pcall(case, number)
        if not ok or wrong then
            check(false, "random patch: " .. tostring(wrong))
            break
        end
    end
    plugin.enable("random", false)
    vim.api.nvim_del_augroup_by_id(group)
    vim.fn.delete(dir, "rf")
    transport.connect = original
end

-- Of a file that is no longer shared, a text that the daemon has since written past is another's: somebody put
-- it back, as by removing a line. After a patch, or a save, nothing older is to come again.
do
    local transport = require("teamtypev.connection")
    local original, confirm = transport.connect, vim.fn.confirm
    local handlers
    local sent = {}
    transport.connect = function(_, _, dispatchers)
        handlers = dispatchers
        local function record(_, method, params)
            table.insert(sent, { method = method, params = params })
        end
        return { send_notification = record, send_request = record }
    end
    local plugin = require("teamtypev")
    local dir = vim.fn.tempname()
    vim.fn.mkdir(dir, "p")
    vim.fn.writefile({ "one" }, dir .. "/file")
    plugin.config("older", {
        cmd = {},
        root_dir = function(_, start)
            start(dir)
        end,
    })
    plugin.enable("older")
    vim.cmd("silent! only! | silent edit " .. vim.fn.fnameescape(dir .. "/file"))
    local buf = vim.api.nvim_get_current_buf()
    local tab
    for _, message in ipairs(sent) do
        tab = message.method == "open" and message.params.tab or tab
    end
    handlers.notification("opened", { tab = tab })
    vim.api.nvim_buf_set_lines(buf, 1, 1, true, { "typed" })
    vim.wait(0)
    handlers.notification("patch", { tab = tab, turn = 1, delta = { edit(0, 0, 0, 0, "theirs\n") } })
    handlers.notification("stopped", { tab = tab, why = "a test" })
    vim.fn.writefile({ "one", "typed" }, dir .. "/file")
    local asked = false
    vim.fn.confirm = function()
        asked = true
        return 2
    end
    pcall(vim.cmd, "silent write")
    check(asked, "an older text on disk is overwritten without a question")
    vim.fn.confirm = confirm
    plugin.enable("older", false)
    vim.cmd("bwipeout!")
    vim.fn.delete(dir, "rf")
    transport.connect = original
end

-- A patch whose text is in the buffer is answered, and not reported as typed, also when applying it ends in an
-- error.
do
    local transport = require("teamtypev.connection")
    local original, apply = transport.connect, changetracker.apply_delta
    local handlers, connection
    local sent = {}
    transport.connect = function(_, _, dispatchers)
        handlers = dispatchers
        local function record(_, method, params)
            table.insert(sent, { method = method, params = params })
        end
        connection = { send_notification = record, send_request = record }
        return connection
    end
    local plugin = require("teamtypev")
    local dir = vim.fn.tempname()
    vim.fn.mkdir(dir, "p")
    vim.fn.writefile({ "one" }, dir .. "/file")
    plugin.config("cut", {
        cmd = {},
        root_dir = function(_, start)
            start(dir)
        end,
    })
    plugin.enable("cut")
    vim.cmd("silent edit " .. vim.fn.fnameescape(dir .. "/file"))
    local tab
    for _, message in ipairs(sent) do
        tab = message.method == "open" and message.params.tab or tab
    end
    handlers.notification("opened", { tab = tab })
    sent = {}
    changetracker.apply_delta = function(buf, delta)
        local applied = apply(buf, delta)
        assert(applied)
        error("fails")
    end
    pcall(handlers.notification, "patch", { tab = tab, turn = 0, delta = { edit(0, 0, 0, 0, "theirs\n") } })
    changetracker.apply_delta = apply
    vim.wait(50)
    local methods = vim.tbl_map(function(message)
        return message.method
    end, sent)
    methods = vim.tbl_filter(function(method)
        return method ~= "cursor"
    end, methods)
    check(vim.deep_equal(methods, { "applied" }), "an error during a patch: " .. vim.inspect(methods))
    -- An error in answering a patch does not stop the user's typing from being sent.
    local is_failing = true
    local function fail_once(_, method, params)
        if is_failing and method == "applied" then
            is_failing = false
            error("fails")
        end
        table.insert(sent, { method = method, params = params })
    end
    connection.send_notification, connection.send_request = fail_once, fail_once
    sent = {}
    pcall(handlers.notification, "patch", { tab = tab, turn = 0, delta = { edit(0, 0, 0, 0, "more\n") } })
    check(not is_failing, "the answer to the second patch fails")
    vim.api.nvim_buf_set_lines(0, 0, 0, false, { "typed" })
    vim.wait(200)
    local is_sent = vim.inspect(sent):find("typed", 1, true) ~= nil
    check(is_sent, "typing is sent after an error in answering a patch: " .. vim.inspect(sent))
    -- A report is made at each keystroke: of a file of 1 MB it takes little more than reading and
    -- writing out the text. Both are timed here, at their fastest of 10, so that a slow or busy machine
    -- slows both.
    local lines = {}
    for i = 1, 55000 do
        lines[i] = "some words, é 漢"
    end
    vim.api.nvim_buf_set_lines(0, 0, -1, false, lines)
    vim.wait(2000)
    local report_ns, plain_ns = math.huge, math.huge
    for i = 1, 10 do
        sent = {}
        vim.api.nvim_buf_set_text(0, i, 0, i, 0, { "a" })
        local start = vim.loop.hrtime()
        vim.wait(5000, function()
            return sent[1] ~= nil
        end, 1)
        report_ns = math.min(report_ns, vim.loop.hrtime() - start)
        check(sent[1] and sent[1].method == "change", "typing in 1 MB is reported")
        start = vim.loop.hrtime()
        vim.json.encode(table.concat(changetracker.get_all_lines_respecting_eol(0), "\n"))
        plain_ns = math.min(plain_ns, vim.loop.hrtime() - start)
    end
    local took = ("a report of 1 MB takes %.1f ms, reading and writing out its text %.1f ms"):format(
        report_ns / 1e6,
        plain_ns / 1e6
    )
    print(took)
    check(report_ns < 4 * plain_ns, took)
    plugin.enable("cut", false)
    vim.cmd("silent! bwipeout!")
    vim.fn.delete(dir, "rf")
    transport.connect = original
end

if failures > 0 then
    print(failures .. " check(s) failed")
    vim.cmd("cquit 1")
end
print("ok")
vim.cmd("qa!")
