-- SPDX-FileCopyrightText: 2024 blinry <mail@blinry.org>
-- SPDX-FileCopyrightText: 2024 zormit <nt4u@kpvn.de>
--
-- SPDX-License-Identifier: AGPL-3.0-or-later

local lsp_util = require("teamtypev.lsp_util")

local M = {}

M.get_all_lines_respecting_eol = lsp_util.get_all_lines_respecting_eol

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

-- Neovim moves marks and cursors by bytes when the text around them is set, which can leave one inside
-- a character. What is typed or deleted from there splits the character: the buffer is then not
-- UTF-8. The start of the character that byte `column` of `line` is in, both from 0.
local function character_start(line, column)
    while (line:byte(column + 1) or 0) >= 0x80 and line:byte(column + 1) < 0xC0 do
        column = column - 1
    end
    return column
end

-- A cursor stays inside one in insert mode too.
local function put_cursors_on_characters(buffer)
    for _, win in ipairs(vim.fn.win_findbuf(buffer)) do
        local cursor = vim.api.nvim_win_get_cursor(win)
        local line = vim.api.nvim_buf_get_lines(buffer, cursor[1] - 1, cursor[1], true)[1]
        local column = character_start(line, cursor[2])
        -- Only then: setting the cursor forgets the column that `j` and `k` aim for.
        if column ~= cursor[2] then
            vim.api.nvim_win_set_cursor(win, { cursor[1], column })
        end
    end
end

-- Marks that `d`a` and the like go to. Neovim keeps the one that `gi` goes to, which `put_cursor_on_character`
-- makes up for.
function M.put_marks_on_characters(buffer)
    local marks = vim.list_extend(vim.fn.getmarklist(buffer), vim.fn.getmarklist())
    for _, mark in ipairs(marks) do
        local of, row, column = unpack(mark.pos)
        local line = of == buffer and vim.api.nvim_buf_get_lines(buffer, row - 1, row, false)[1]
        if line and column <= #line then
            local start = character_start(line, column - 1)
            if start ~= column - 1 then
                vim.fn.setpos(mark.mark, { buffer, row, start + 1, 0 })
            end
        end
    end
end

-- To call as insert mode begins, also one that `gi` or another buffer's return puts inside a character.
function M.put_cursor_on_character()
    local row, column = unpack(vim.api.nvim_win_get_cursor(0))
    local line = vim.api.nvim_get_current_line()
    local start = character_start(line, column)
    if start ~= column then
        vim.api.nvim_win_set_cursor(0, { row, start })
        -- Else Neovim puts the cursor back after `InsertEnter`.
        vim.v.char = "x"
    end
end

-- Apply a delta from the daemon to the buffer.
-- Returns true, or false and a reason if the delta could not be applied (the buffer is then unchanged).
function M.apply_delta(buffer, delta)
    local text_edits = teamtypev_delta_to_lsp_text_edits(delta)

    -- A buffer the user made `nomodifiable` still shows the shared file.
    local modifiable = vim.bo[buffer].modifiable
    vim.bo[buffer].modifiable = true
    -- Nor does it warn (W10, which also waits a second) that others change a `readonly` one.
    local readonly = vim.bo[buffer].readonly
    vim.bo[buffer].readonly = false
    local ok, applied, reason = pcall(lsp_util.apply_text_edits, text_edits, buffer, "utf-32")
    vim.bo[buffer].modifiable = modifiable
    vim.bo[buffer].readonly = readonly
    if not ok then
        return false, tostring(applied)
    end
    if applied then
        put_cursors_on_characters(buffer)
    end
    return applied, reason
end

return M
