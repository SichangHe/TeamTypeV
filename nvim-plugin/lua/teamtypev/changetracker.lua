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
    return applied, reason
end

return M
