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

if failures > 0 then
    print(failures .. " check(s) failed")
    vim.cmd("cquit 1")
end
print("ok")
vim.cmd("qa!")
