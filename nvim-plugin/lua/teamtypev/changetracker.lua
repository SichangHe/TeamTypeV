-- SPDX-FileCopyrightText: 2024 blinry <mail@blinry.org>
-- SPDX-FileCopyrightText: 2024 zormit <nt4u@kpvn.de>
--
-- SPDX-License-Identifier: AGPL-3.0-or-later

local sync = require("vim.lsp.sync")
local lsp_util = require("teamtypev.lsp_util")

local M = {}

-- Used to note that changes to buffers should be ignored, and not be sent out as deltas.
-- We use this variable when we make changes to buffers ourselves.
local ignore_edits = false
-- Per buffer, the function that takes its content as known to the daemon.
local resync = {}

M.get_all_lines_respecting_eol = lsp_util.get_all_lines_respecting_eol

-- Checks whether an TextDocumentContentChangeEvent has no effect.
local function is_empty(diff)
    return diff.text == ""
        and diff.range["start"].line == diff.range["end"].line
        and diff.range["start"].character == diff.range["end"].character
end

-- Convert an LSP TextDocumentContentChangeEvent to a TeamTypeV delta.
local function lsp_diff_to_teamtypev_delta(diff)
    return {
        {
            range = diff.range,
            replacement = diff.text,
        },
    }
end

-- Convert a TeamTypeV delta to a list of LSP `TextEdit`s.
local function teamtypev_delta_to_lsp_text_edits(delta)
    local text_edits = {}
    for _, replacement in ipairs(delta) do
        local text_edit = {
            range = replacement.range,
            newText = replacement.replacement,
        }
        table.insert(text_edits, text_edit)
    end
    return text_edits
end

-- Shrink first_line, last_line and new_last_line to only contain the lines that are actually different.
local function shrink_to_modified_line_range(prev_lines, curr_lines, first_line, last_line, new_last_line)
    while
        first_line < last_line
        and first_line < new_last_line
        and prev_lines[first_line + 1] == curr_lines[first_line + 1]
    do
        first_line = first_line + 1
    end

    -- Also when the number of lines changed: else a line typed before the daemon answered `open`, or a formatter,
    -- would delete and re-insert all lines up to the end, and with them what others do there at the same time.
    -- A line stays in both ranges if the number is the same, as the lines then differ inside.
    local n_min = last_line == new_last_line and 1 or 0
    while
        last_line > first_line + n_min
        and new_last_line > first_line + n_min
        and prev_lines[last_line] == curr_lines[new_last_line]
    do
        last_line = last_line - 1
        new_last_line = new_last_line - 1
    end
    return first_line, last_line, new_last_line
end

-- Fix some aspects of the TextDocumentContentChangeEvent produced by vim.lsp.sync.compute_diff
-- to make them more concise, or more logical. Often, this has something to do with the final newline.
local function fix_diff(diff, prev_lines, curr_lines)
    -- Note: line/character indices in diff are zero-based.

    -- Special case: If the entire content is deleted, undo the special treatment introduced in
    -- https://github.com/neovim/neovim/pull/29904. We think it's incorrect. :P
    if #curr_lines == 1 and curr_lines[1] == "" then
        diff.range["start"].line = 0
    end

    -- TODO: Simplify the solution?
    -- For example, pull tests into good variable names like "ends_with_newline".
    -- TODO: Update the following comment to describe the problem and the solution more clearly.

    -- Sometimes, Neovim deletes full lines by deleting the last line, plus an imaginary newline at the end. For example, to delete the second line, Neovim would delete from (line: 1, column: 0) to (line: 2, column 0).
    -- But, in the case of deleting the last line, what we expect in the rest of TeamTypeV is to delete the newline *before* the line.
    -- So let's change the deleted range to (line: 0, column: [last character of the first line]) to (line: 1, column: [last character of the second line]).

    if diff.range["end"].line == #prev_lines then
        -- Range spans to a line one after the visible buffer lines.
        if diff.range["start"].line == 0 then
            -- The range starts on the first line, so we can't "shift the range backwards".
            -- Instead, we just shorten the range by one character.
            diff.range["end"].line = diff.range["end"].line - 1
            diff.range["end"].character = vim.fn.strchars(prev_lines[#prev_lines])
            if string.sub(diff.text, -1) == "\n" then
                -- The replacement ends with a newline.
                -- Drop it, because we shortened the range not to include the newline.
                diff.text = string.sub(diff.text, 1, -2)
            end
        else
            -- The range doesn't start on the first line.
            if diff.range["end"].character == 0 then
                -- The range ends at the beginning of the line after the visible lines.
                if string.sub(diff.text, -1) == "\n" then
                    -- The replacement ends with a newline.
                    -- Drop it, and shorten the range by one character.
                    diff.text = string.sub(diff.text, 1, -2)
                    diff.range["end"].line = diff.range["end"].line - 1
                    diff.range["end"].character = vim.fn.strchars(prev_lines[diff.range["end"].line + 1])
                elseif diff.range["start"].character == 0 then
                    -- Operation applies to beginning of lines, that means it's possible to shift it back.
                    -- Modify edit, s.t. not the last \n, but the one before is replaced.
                    diff.range["start"].line = diff.range["start"].line - 1
                    diff.range["end"].line = diff.range["end"].line - 1
                    diff.range["start"].character = vim.fn.strchars(prev_lines[diff.range["start"].line + 1])
                    diff.range["end"].character = vim.fn.strchars(prev_lines[diff.range["end"].line + 1])
                else
                    vim.api.nvim_err_writeln(
                        "[teamtypev] We don't know how to handle this case for a deletion after the last visible line. Please file a bug."
                    )
                end
            else
                vim.api.nvim_err_writeln(
                    "[teamtypev] We think a delta ending inside the line after the visible ones cannot happen. Please file a bug."
                )
            end
        end
    end

    -- In some cases, we can still want to make the delta prettier.
    if
        diff.range["end"].character == 0
        and string.sub(diff.text, 1, 1) == "\n"
        and diff.range["start"].character == vim.fn.strchars(prev_lines[diff.range["start"].line + 1])
        and diff.range["start"].line < diff.range["end"].line
    then
        -- Range starts at the end of a line, and spans the newline after it, but also begins with a newline.
        -- This newline is redundant, and leads to less-pretty diffs. Remove it.
        diff.text = string.sub(diff.text, 2, -1)
        diff.range["start"].line = diff.range["start"].line + 1
        diff.range["start"].character = 0
    end

    if
        diff.range["end"].character == 0
        and string.sub(diff.text, -1) == "\n"
        and diff.range["start"].line < diff.range["end"].line
    then
        -- Range ends on the beginning of a line, but the replacement ends with a newline.
        -- This newline is redundant, and leads to less-pretty diffs. Remove it.
        diff.text = string.sub(diff.text, 1, -2)
        diff.range["end"].line = diff.range["end"].line - 1
        diff.range["end"].character = vim.fn.strchars(prev_lines[diff.range["end"].line + 1])
    end

    return diff
end

-- Byte index (0-based) of the 0-based character (Unicode scalar value) index `ci` in `s`, or nil if
-- `ci` is past the end of `s`.
local function byte_index(s, ci)
    if ci < 0 or ci > vim.fn.strchars(s) then
        return nil
    end
    local n, i = 0, 1
    while n < ci do
        i = i + 1
        while i <= #s and s:byte(i) >= 0x80 and s:byte(i) < 0xC0 do
            i = i + 1
        end
        n = n + 1
    end
    return i - 1
end

-- The text of `lines` with the range of `diff` replaced by its text, exactly as the daemon would
-- apply it (positions count characters, lines end at "\n"). Returns nil if the range is invalid.
local function apply_diff_to_lines(lines, diff)
    local s, e = diff.range["start"], diff.range["end"]
    if s.line < 0 or e.line >= #lines or s.line > e.line or (s.line == e.line and s.character > e.character) then
        return nil
    end
    local sb, eb = byte_index(lines[s.line + 1], s.character), byte_index(lines[e.line + 1], e.character)
    if sb == nil or eb == nil then
        return nil
    end
    local before = {}
    for i = 1, s.line do
        before[#before + 1] = lines[i]
    end
    before[#before + 1] = lines[s.line + 1]:sub(1, sb)
    local after = { lines[e.line + 1]:sub(eb + 1) }
    for i = e.line + 2, #lines do
        after[#after + 1] = lines[i]
    end
    return table.concat(before, "\n") .. diff.text .. table.concat(after, "\n")
end

-- A diff that turns `prev_lines` into `curr_lines` and does not depend on Neovim's change hints:
-- replace everything between the common prefix and the common suffix.
local function full_diff(prev_lines, curr_lines)
    local prev_text, curr_text = table.concat(prev_lines, "\n"), table.concat(curr_lines, "\n")
    local plen, clen = #prev_text, #curr_text
    local p = 0
    while p < plen and p < clen and prev_text:byte(p + 1) == curr_text:byte(p + 1) do
        p = p + 1
    end
    local q = 0
    while q < plen - p and q < clen - p and prev_text:byte(plen - q) == curr_text:byte(clen - q) do
        q = q + 1
    end
    -- Do not split a multibyte character.
    local function is_cont(b)
        return b ~= nil and b >= 0x80 and b < 0xC0
    end
    while p > 0 and (is_cont(prev_text:byte(p + 1)) or is_cont(curr_text:byte(p + 1))) do
        p = p - 1
    end
    while q > 0 and (is_cont(prev_text:byte(plen - q + 1)) or is_cont(curr_text:byte(clen - q + 1))) do
        q = q - 1
    end
    local function position(lines, byte_offset)
        local rest = byte_offset
        for i, line in ipairs(lines) do
            if rest <= #line then
                return { line = i - 1, character = vim.fn.strchars(line:sub(1, rest)) }
            end
            rest = rest - #line - 1
        end
    end
    return {
        range = { start = position(prev_lines, p), ["end"] = position(prev_lines, plen - q) },
        text = curr_text:sub(p + 1, clen - q),
    }
end

-- The delta turning the logical lines `prev_lines` into `curr_lines`, or nil if they are the same.
function M.delta_between(prev_lines, curr_lines)
    local diff = full_diff(prev_lines, curr_lines)
    if not is_empty(diff) then
        return lsp_diff_to_teamtypev_delta(diff)
    end
end

-- Subscribes the callback to changes for a given buffer id and reports with a delta.
--
-- The delta can be expected to be in the format as specified in the daemon-editor protocol.
-- The callback also gets the logical lines the delta leads to. The listener detaches once `is_live` returns false.
function M.track_changes(buffer, initial_lines, callback, is_live)
    -- Used to remember the previous content of the buffer, so that we can
    -- calculate the difference between the previous and the current content.
    local prev_lines = initial_lines

    -- Computes a TeamTypeV delta containing the changes between curr_lines and prev_lines.
    -- If the delta is not empty, call the callback.
    local function line_change(first_line, last_line, new_last_line)
        -- Our own changes are not sent. Reading the whole buffer for each of their many parts would freeze Neovim,
        -- so `apply_delta` resyncs once at the end.
        if ignore_edits then
            return
        end

        -- TODO: optimize with a cache
        local curr_lines = M.get_all_lines_respecting_eol(buffer)

        local prev_lines_copy = prev_lines
        prev_lines = curr_lines

        -- Neovim's change hints are not always consistent with the buffer contents (e.g. when deleting down to a
        -- single empty line), and the diff computed from them is sometimes wrong. The line counts must match:
        local hints_consistent = (new_last_line - first_line) - (last_line - first_line)
            == #curr_lines - #prev_lines_copy

        local diff
        if hints_consistent then
            -- When the line ranges are larger then the actual differences, compute_diff will compute
            -- unnecessarily large diffs. We can fix this by hand.
            first_line, last_line, new_last_line =
                shrink_to_modified_line_range(prev_lines_copy, curr_lines, first_line, last_line, new_last_line)

            local ok, computed = pcall(
                sync.compute_diff,
                prev_lines_copy,
                curr_lines,
                first_line,
                last_line,
                new_last_line,
                "utf-32",
                "\n"
            )
            if ok and computed then
                diff = fix_diff(computed, prev_lines_copy, curr_lines)
            end
        end

        -- The daemon applies our delta to what we sent before. The delta must turn that into the current buffer
        -- content. If it does not (or is not even a valid range), fall back to a diff that is right by construction;
        -- a wrong delta would make this editor and the daemon silently diverge.
        if diff == nil or apply_diff_to_lines(prev_lines_copy, diff) ~= table.concat(curr_lines, "\n") then
            diff = full_diff(prev_lines_copy, curr_lines)
        end

        if is_empty(diff) then
            return
        end

        local delta = lsp_diff_to_teamtypev_delta(diff)
        callback(delta, curr_lines)
    end

    local function take_buffer()
        prev_lines = M.get_all_lines_respecting_eol(buffer)
    end
    resync[buffer] = take_buffer

    -- Step 1: Register a callback to catch all future buffer changes.
    vim.api.nvim_buf_attach(buffer, false, {
        on_lines = function(
            _the_literal_string_lines --[[@diagnostic disable-line]],
            _buffer_handle --[[@diagnostic disable-line]],
            _changedtick, --[[@diagnostic disable-line]]
            first_line,
            last_line,
            new_last_line
        )
            if is_live and not is_live() then
                return true
            end

            -- First, clear the "modified" option, so that the buffer is not displayed as dirty.
            -- Being modified doesn't have meaning for teamtypev-enabled files.
            vim.api.nvim_buf_set_option(buffer, "modified", false)

            -- Line counts that we get called with are zero-based.
            -- last_line and new_last_line are exclusive

            line_change(first_line, last_line, new_last_line)
        end,
        on_detach = function()
            if resync[buffer] == take_buffer then
                resync[buffer] = nil
            end
        end,
    })

    -- 'fileformat' and 'endofline' change the text without changing any line.
    vim.api.nvim_create_autocmd("OptionSet", {
        pattern = { "fileformat", "endofline" },
        callback = function()
            if is_live and not is_live() then
                return true
            end
            if vim.api.nvim_get_current_buf() == buffer then
                line_change(0, #prev_lines, #M.get_all_lines_respecting_eol(buffer))
            end
        end,
    })

    -- Step 2: Initially compare the current buffer contents to the `initial_lines`, and maybe send out a diff.
    local curr_lines = M.get_all_lines_respecting_eol(buffer)
    -- A pristine new buffer has eol enabled but still writes zero bytes until the first edit.
    if
        #prev_lines == 1
        and prev_lines[1] == ""
        and not vim.bo[buffer].modified
        and #curr_lines == 2
        and curr_lines[1] == ""
        and curr_lines[2] == ""
    then
        return
    end
    line_change(0, #prev_lines, #curr_lines)
end

-- Neovim moves a cursor by bytes when the text around it is set, which can leave it inside a
-- character. It stays there in insert mode, so what is typed next splits the character: the buffer is
-- then not UTF-8, and nothing of it can be shared.
local function put_cursors_on_characters(buffer)
    for _, win in ipairs(vim.fn.win_findbuf(buffer)) do
        local cursor = vim.api.nvim_win_get_cursor(win)
        local line = vim.api.nvim_buf_get_lines(buffer, cursor[1] - 1, cursor[1], true)[1]
        local column = cursor[2]
        while column > 0 and (line:byte(column + 1) or 0) >= 0x80 and line:byte(column + 1) < 0xC0 do
            column = column - 1
        end
        -- Only then: setting the cursor forgets the column that `j` and `k` aim for.
        if column ~= cursor[2] then
            vim.api.nvim_win_set_cursor(win, { cursor[1], column })
        end
    end
end

-- Apply a delta from the daemon to the buffer without reporting it back as an edit.
-- Returns true, or false and a reason if the delta could not be applied (the buffer is then unchanged).
function M.apply_delta(buffer, delta)
    local text_edits = teamtypev_delta_to_lsp_text_edits(delta)

    -- A buffer the user made `nomodifiable` still shows the shared file.
    local modifiable = vim.bo[buffer].modifiable
    vim.bo[buffer].modifiable = true
    ignore_edits = true
    -- pcall, so that an error cannot leave `ignore_edits` set, which would silence all further edits.
    local ok, applied, reason = pcall(lsp_util.apply_text_edits, text_edits, buffer, "utf-32")
    ignore_edits = false
    if resync[buffer] then
        resync[buffer]()
    end
    vim.bo[buffer].modifiable = modifiable
    if not ok then
        return false, tostring(applied)
    end
    if applied then
        put_cursors_on_characters(buffer)
    end
    return applied, reason
end

return M
