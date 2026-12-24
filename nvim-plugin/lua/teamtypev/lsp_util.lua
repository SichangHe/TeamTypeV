-- SPDX-FileCopyrightText: 2019 Neovim contributors
--
-- SPDX-License-Identifier: Apache-2.0

local M = {}

-- These functions are taken from the Neovim source code:
-- https://github.com/neovim/neovim/blob/master/runtime/lua/vim/lsp/util.lua

local function nchars(s)
    return vim.fn.strchars(s)
end

-- Byte index (0-based) of character `ci`, clamped to the current line for stale cursors.
-- Characters are Unicode scalar values, as the daemon counts them.
function M.byte_index(s, ci)
    local n, i = 0, 1
    while n < ci and i <= #s do
        i = i + 1
        while i <= #s and s:byte(i) >= 0x80 and s:byte(i) < 0xC0 do
            i = i + 1
        end
        n = n + 1
    end
    return i - 1
end

--- The "logical" buffer content, as the daemon has it: lines that join with "\n" to the file's text.
--- If 'eol' is on, that's like a virtual empty line after the current lines. With 'fileformat' `dos`,
--- the CR of each CRLF line end is part of its line.
function M.get_all_lines_respecting_eol(bufnr)
    local lines = vim.api.nvim_buf_get_lines(bufnr, 0, -1, true)
    if vim.bo[bufnr].eol then
        table.insert(lines, "")
    end
    if vim.bo[bufnr].fileformat == "dos" then
        for i = 1, #lines - 1 do
            lines[i] = lines[i] .. "\r"
        end
    end
    return lines
end

-- The edits of a `dos` buffer in buffer positions, where no position is between a CR and its LF and
-- line ends are not written out. Nil if the new text has a bare LF, which such a buffer cannot hold.
local function crlf_edits(edits, logical)
    local function in_line_end(line, char)
        return line < #logical - 1 and logical[line + 1]:sub(-1) == "\r" and char == nchars(logical[line + 1])
    end
    local result = {}
    for _, edit in ipairs(edits) do
        local e = vim.deepcopy(edit)
        if in_line_end(e.start_line, e.start_char) then
            e.start_char = e.start_char - 1
            e.text = "\r" .. e.text
        end
        if in_line_end(e.end_line, e.end_char) then
            e.end_line, e.end_char = e.end_line + 1, 0
            e.text = e.text .. "\n"
        end
        e.text = e.text:gsub("\r\n", "\0")
        if e.text:find("\n", 1, true) then
            return nil
        end
        e.text = e.text:gsub("%z", "\n")
        table.insert(result, e)
    end
    return result
end

--- Applies a list of text edits (all positions refer to the text before any edit), as the daemon sends them.
---
--- Positions are (line, character) in the "logical" text of `get_all_lines_respecting_eol`. `character`
--- counts Unicode scalar values.
---
--- All edits are validated first. If they are not all valid, or applying throws, the buffer is left as it was
--- and `false, reason` is returned. Otherwise returns `true`.
---
--- Afterwards the buffer is in canonical form: 'eol' is on iff the logical text has at least two logical
--- lines and ends with "\n". The logical text is exactly what the edits describe; a `dos` buffer that
--- cannot hold it becomes `unix`, with the CRs in its lines.
---@param text_edits table list of `TextEdit` objects
---@param bufnr integer Buffer id
---@param offset_encoding string must be "utf-32"
---@return boolean ok
---@return string? reason
function M.apply_text_edits(text_edits, bufnr, offset_encoding)
    vim.validate({
        text_edits = { text_edits, "t", false },
        bufnr = { bufnr, "number", false },
        offset_encoding = { offset_encoding, "string", false },
    })
    if offset_encoding ~= "utf-32" then
        return false, "only utf-32 offsets are supported"
    end
    if not next(text_edits) then
        return true
    end
    if not vim.api.nvim_buf_is_loaded(bufnr) then
        return false, "buffer is not loaded"
    end
    if not vim.bo[bufnr].modifiable then
        return false, "buffer is not modifiable"
    end

    local orig_lines = vim.api.nvim_buf_get_lines(bufnr, 0, -1, true)
    local orig_eol = vim.bo[bufnr].eol
    local orig_fileformat = vim.bo[bufnr].fileformat
    local logical = M.get_all_lines_respecting_eol(bufnr)

    -- Validate, normalize reversed ranges, and index.
    local edits = {}
    for index, text_edit in ipairs(text_edits) do
        local s, e = text_edit.range.start, text_edit.range["end"]
        if s.line > e.line or (s.line == e.line and s.character > e.character) then
            s, e = e, s
        end
        for _, p in ipairs({ s, e }) do
            local line = logical[p.line + 1]
            if p.line < 0 or line == nil or p.character < 0 or p.character > nchars(line) then
                return false, "position out of range"
            end
        end
        table.insert(edits, {
            index = index,
            start_line = s.line,
            start_char = s.character,
            end_line = e.line,
            end_char = e.character,
            text = text_edit.newText,
        })
    end

    -- Order by position (ascending) and check that edits do not overlap.
    table.sort(edits, function(a, b)
        if a.start_line ~= b.start_line then
            return a.start_line < b.start_line
        end
        if a.start_char ~= b.start_char then
            return a.start_char < b.start_char
        end
        if a.end_line ~= b.end_line then
            return a.end_line < b.end_line
        end
        if a.end_char ~= b.end_char then
            return a.end_char < b.end_char
        end
        return a.index < b.index
    end)
    for i = 2, #edits do
        local prev, cur = edits[i - 1], edits[i]
        if prev.end_line > cur.start_line or (prev.end_line == cur.start_line and prev.end_char > cur.start_char) then
            return false, "overlapping edits"
        end
    end

    -- One edit for those that touch, such as the insertion and the deletion of a replacement.
    local merged = {}
    for _, e in ipairs(edits) do
        local prev = merged[#merged]
        if prev and prev.end_line == e.start_line and prev.end_char == e.start_char then
            prev.end_line, prev.end_char, prev.text = e.end_line, e.end_char, prev.text .. e.text
        else
            table.insert(merged, e)
        end
    end
    edits = merged

    local becomes_unix = false
    if orig_fileformat == "dos" then
        local converted = crlf_edits(edits, logical)
        becomes_unix = converted == nil
        edits = converted or edits
    end

    local function restore()
        vim.bo[bufnr].fileformat = orig_fileformat
        vim.bo[bufnr].eol = orig_eol
        vim.api.nvim_buf_set_lines(bufnr, 0, -1, true, orig_lines)
    end

    local ok, err = pcall(function()
        if becomes_unix then
            vim.bo[bufnr].fileformat = "unix"
            local lines = vim.list_slice(logical, 1, orig_eol and #logical - 1 or #logical)
            vim.api.nvim_buf_set_lines(bufnr, 0, -1, true, lines)
        end

        -- Make the implicit final newline explicit, so that every logical position is a buffer position.
        -- (First clear 'eol', then add the line: the last change notification then sees consistent state.)
        if orig_eol then
            vim.bo[bufnr].eol = false
            vim.api.nvim_buf_set_lines(bufnr, #orig_lines, #orig_lines, true, { "" })
        end

        -- Apply from the end, so earlier positions stay valid.
        for i = #edits, 1, -1 do
            local e = edits[i]
            local start_text = vim.api.nvim_buf_get_lines(bufnr, e.start_line, e.start_line + 1, true)[1]
            local end_text = vim.api.nvim_buf_get_lines(bufnr, e.end_line, e.end_line + 1, true)[1]
            vim.api.nvim_buf_set_text(
                bufnr,
                e.start_line,
                M.byte_index(start_text, e.start_char),
                e.end_line,
                M.byte_index(end_text, e.end_char),
                vim.split(e.text, "\n", { plain = true })
            )
        end

        -- Back to canonical form: a final empty line (of at least two) becomes the implicit newline.
        -- (First set 'eol', then remove the line, for the same reason as above.)
        local n = vim.api.nvim_buf_line_count(bufnr)
        if n >= 2 and vim.api.nvim_buf_get_lines(bufnr, n - 1, n, true)[1] == "" then
            vim.bo[bufnr].eol = true
            vim.api.nvim_buf_set_lines(bufnr, n - 1, n, true, {})
        end
    end)
    if not ok then
        pcall(restore)
        return false, tostring(err)
    end
    return true
end

return M
