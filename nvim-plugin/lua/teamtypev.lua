-- SPDX-FileCopyrightText: 2025 blinry <mail@blinry.org>
-- SPDX-FileCopyrightText: 2025 zormit <nt4u@kpvn.de>
--
-- SPDX-License-Identifier: AGPL-3.0-or-later

local changetracker = require("teamtypev.changetracker")
local connection = require("teamtypev.connection")
local cursor = require("teamtypev.cursor")
local debug = require("teamtypev.logging").debug
local helpers = require("teamtypev.helpers")

-- `teamtypev client --session` keeps what the daemon knows: unanswered edits, reconnecting, saving
-- without a daemon. Here, a change is reported as the whole text, a patch is applied only when nothing
-- newer is unreported, and a new client is told the counts and the text. See docs/editor-session.md.

local M = {}

local SAVE_WAIT_MS = 16000
-- For the next saves once one found the daemon not answering: `:wa` waits for it once.
local HUNG_WAIT_MS = 1000
local PROBE_WAIT_MS = 2000
local RESTART_WAIT_MS = 5000
local QUIT_WAIT_MS = 2000
local BOM = "\239\187\191"
local N_REPORTED_KEPT = 3
local HELD_POLL_MS = 500
-- How long others' text waits for a completion menu that nothing is chosen from.
local MENU_WAIT_MS = 2000

-- Registry of possible configurations.
local configurations = {}

-- The running clients, one per configuration and folder: `name`, `root_dir`, `cmd`, `rpc`, `answered`
-- (`hello` was), `pid`, `down` (no daemon), `is_hung` (the daemon answered no save) and `restarts`, the
-- times at which one ended.
local clients = {}

-- The sessions by buffer: `client`, `id`, `path`, `uri`, `turn`, `seen`, `tick` (the `changedtick` that
-- the client has the text of), `synced` (the daemon shares it; until then the buffer is an ordinary one),
-- `opened_with` (the text of `open`, until then), `common` (the last text that the file is known to hold) and
-- `reported`, the last texts that the client was given: the daemon may have written any of them.
local tabs = {}

-- Buffers that the client refused or stopped sharing, by buffer: `why`, `common`, `reported` and `was_shared`.
local unshared = {}

-- The journals, by buffer, that a client which gave up left: once the buffer is saved, the file has their text,
-- and a later client is not to report that it lacks it.
local dead_journals = {}

local write_guards = vim.api.nvim_create_augroup("TeamtypevWriteGuard", {})

function M.config(name, cfg)
    if cfg.cmd == nil then
        error("Configuration '" .. name .. "' should have a `cmd` to specify which collaboration tool to launch.")
    end

    if cfg.root_markers == nil and cfg.root_dir == nil then
        error(
            "Configuration '"
                .. name
                .. "' should either have a `root_markers` or a `root_dir` to determine launch condition."
        )
    end
    configurations[name] = { cfg = cfg, enabled = false }
end

function M.enable(name, enable)
    if enable == nil then
        enable = true
    end

    configurations[name].enabled = enable
end

function M.status()
    if unshared[vim.api.nvim_get_current_buf()] then
        return "TeamTypeV: not shared"
    end
    if #clients == 0 then
        return ""
    end

    for _, client in ipairs(clients) do
        if client.down or not client.rpc then
            return "TeamTypeV: offline"
        end
    end
    for _, tab in pairs(tabs) do
        if not tab.synced then
            return "TeamTypeV: offline"
        end
    end
    local result = "TeamTypeV: "

    local n = cursor.number_of_cursors()
    if n > 0 then
        result = result .. cursor.short_cursor_description()
    else
        result = result .. "active"
    end

    return result
end

local function warn(message)
    vim.notify("TeamTypeV: " .. message, vim.log.levels.WARN)
end

-- The text that the daemon shares for this buffer.
local function shared_text(buf)
    local lines = changetracker.get_all_lines_respecting_eol(buf)
    if vim.bo[buf].bomb then
        lines[1] = BOM .. lines[1]
    end
    return table.concat(lines, "\n")
end

-- The number of the first line that holds bytes which are not UTF-8, or nil: the client cannot read a
-- message with them, and ends. Reads the whole text, about 7 ms per MB.
local function broken_line(text)
    local function is_utf_8(part)
        -- Neovim's encoder lets these through, which UTF-8 never has. NUL would make it take any bytes.
        return not part:find("[\192\193\245-\255]") and pcall(vim.fn.json_encode, (part:gsub("%z", "")))
    end
    if is_utf_8(text) then
        return nil
    end
    for number, line in ipairs(vim.split(text, "\n", { plain = true })) do
        if not is_utf_8(line) then
            return number
        end
    end
end

local function why_broken(line)
    return ("line %d holds bytes that are not UTF-8"):format(line)
end

-- The text of the file, or nil.
local function disk_text(path)
    local file = io.open(path, "rb")
    if not file then
        return nil
    end
    local text = file:read("*a")
    file:close()
    return text
end

-- A client that ended takes nothing; the next one is told all.
local function send(tab, method, params)
    local rpc = tab.client.rpc
    if rpc then
        params.tab = tab.id
        rpc:send_notification(method, params)
    end
end

-- Keeps the last few texts that the client was given: it may not have had the daemon write them yet. An
-- older one on disk was put there by somebody, such as who removed a line or restored a version.
local function note_reported(tab, text)
    if tab.reported[#tab.reported] ~= text then
        table.insert(tab.reported, text)
        if #tab.reported > N_REPORTED_KEPT then
            table.remove(tab.reported, 1)
        end
    end
end

local function send_open(tab, text, resume)
    note_reported(tab, text)
    send(tab, "open", { uri = tab.uri, text = text, resume = resume })
end

-- Where the new text of the last change ends in the shared text, which tells which of equal characters
-- is new: after `yyp` it is the second line, though the cursor is at its start.
local function point(buf, at)
    if not at then
        return nil
    end
    local row, column = unpack(at)
    -- Neovim counts whole lines: without a final newline, the text ends with the last one.
    local n_rows = vim.api.nvim_buf_line_count(buf)
    if row >= n_rows and not vim.bo[buf].eol then
        row, column = n_rows - 1, math.huge
    end
    local line = vim.api.nvim_buf_get_lines(buf, row, row + 1, false)[1] or ""
    local bom = (row == 0 and vim.bo[buf].bomb) and 1 or 0
    return { line = row, character = vim.fn.strchars(line:sub(1, math.min(column, #line))) + bom }
end

-- Gives the client the text if the buffer changed since the last report, or if `even_unchanged`.
local function report(tab, even_unchanged)
    -- While a patch is in the buffer and unanswered, its text would count as typed.
    if tabs[tab.buf] ~= tab or tab.opened_with or tab.landing or not vim.api.nvim_buf_is_loaded(tab.buf) then
        return
    end
    local tick = vim.api.nvim_buf_get_changedtick(tab.buf)
    if tick == tab.tick and not even_unchanged then
        return
    end
    local text = shared_text(tab.buf)
    local line = broken_line(text)
    if line then
        if tab.broken ~= line then
            warn(
                ("%s: %s, so nothing is shared from or into this buffer until that is mended."):format(
                    tab.path,
                    why_broken(line)
                )
            )
        end
        tab.broken, tab.tick = line, tick
        return
    end
    if tab.broken then
        vim.notify(("TeamTypeV: %s is shared again"):format(tab.path))
    end
    -- Those that wait were made before this: the daemon sends them again.
    tab.turn, tab.tick, tab.held, tab.broken = tab.turn + 1, tick, {}, nil
    note_reported(tab, text)
    if tab.resume_due then
        tab.resume_due = nil
        send_open(tab, text, { turn = tab.turn, seen = tab.seen })
    else
        send(tab, "change", { text = text, point = point(tab.buf, tab.changed_at) })
    end
    tab.changed_at = nil
end

-- One report for all changes that a command makes in one go.
local function report_soon(tab)
    if not tab.report_due then
        tab.report_due = true
        vim.schedule(function()
            tab.report_due = false
            report(tab)
        end)
    end
end

-- The buffer is an ordinary one again.
local function restore(tab)
    if tab.synced and vim.api.nvim_buf_is_valid(tab.buf) then
        vim.bo[tab.buf].autoread = tab.autoread
        vim.b[tab.buf].teamtypev = nil
    end
end

-- Ends a session. `discard`: the user chose to leave the buffer unsaved. `drop`: Neovim writes the file
-- itself, so what the daemon has not answered is not to be sent to it.
local function close(buf, discard, drop)
    local tab = tabs[buf]
    if tab then
        if not discard and not drop then
            report(tab)
        end
        send(tab, "close", { discard = discard, drop = drop })
        restore(tab)
        tabs[buf] = nil
        cursor.untrack_cursor(buf)
    end
    unshared[buf] = nil
    if vim.api.nvim_buf_is_valid(buf) then
        vim.api.nvim_clear_autocmds({ group = write_guards, buffer = buf })
    end
end

-- The buffer is an ordinary one again; sharing is tried anew when it is saved.
local function stopped(tab, why)
    local before = unshared[tab.buf]
    send(tab, "close", { discard = false })
    restore(tab)
    tabs[tab.buf] = nil
    cursor.untrack_cursor(tab.buf)
    -- A file that holds the newest text given will not get an older one written over it.
    local newest = tab.reported[#tab.reported]
    if newest and disk_text(tab.path) == newest then
        tab.common, tab.reported = newest, { newest }
    end
    unshared[tab.buf] = {
        why = why,
        common = tab.common,
        reported = tab.reported,
        was_shared = tab.synced or (before and before.was_shared),
    }
    if tab.synced then
        warn(
            ("%s is no longer shared: %s. :w writes it as an ordinary file and tries to share it again."):format(
                tab.path,
                why
            )
        )
    elseif not before or before.why ~= why then
        vim.notify(("TeamTypeV: %s is not shared: %s"):format(tab.path, why), vim.log.levels.INFO)
    end
end

-- Why the text of the buffer cannot be the shared one, or nil.
local function unshareable(buf)
    local encoding = vim.bo[buf].fileencoding
    local line = broken_line(shared_text(buf))
    if line then
        return why_broken(line)
    end
    if encoding ~= "" and encoding ~= "utf-8" then
        return "only UTF-8 files are shared, and Neovim read it as " .. encoding
    end
    if vim.bo[buf].fileformat == "mac" then
        return "files with CR line ends are not shared"
    end
end

local function open_tab(client, buf)
    local path = vim.api.nvim_buf_get_name(buf)
    local why = unshareable(buf)
    if why then
        vim.notify(("TeamTypeV: %s is not shared: %s"):format(path, why), vim.log.levels.INFO)
        return
    end
    local tab = {
        buf = buf,
        client = client,
        id = ("%x-%x%x"):format(vim.fn.getpid(), vim.loop.hrtime(), math.random(0, 0xffffff)),
        path = path,
        uri = vim.uri_from_bufnr(buf),
        turn = 0,
        seen = 0,
        n_failures = 0,
        -- Patches that wait until the user's command ends.
        held = {},
        -- Others' cursors that are in a text that the buffer does not have yet: drawn once it has.
        cursors_behind = {},
        reported = vim.list_extend({}, unshared[buf] and unshared[buf].reported or {}),
    }
    tabs[buf] = tab
    -- What was typed before is reported once the daemon has the file.
    local typed = vim.bo[buf].modified
    tab.opened_with = typed and (disk_text(path) or "") or shared_text(buf)
    tab.common = tab.opened_with
    tab.tick = not typed and vim.api.nvim_buf_get_changedtick(buf) or nil
    vim.api.nvim_buf_attach(buf, false, {
        on_bytes = function(_, _, _, row, column, _, _, _, _, new_rows, new_column)
            if tabs[buf] ~= tab then
                return true
            end
            tab.changed_at = { row + new_rows, new_rows == 0 and column + new_column or new_column }
            report_soon(tab)
        end,
    })
    send_open(tab, tab.opened_with)
end

local open_buffer

local function share_again(buf)
    -- Opening a file that was deleted would create it again.
    if unshared[buf] and vim.api.nvim_buf_is_loaded(buf) and vim.loop.fs_stat(vim.api.nvim_buf_get_name(buf)) then
        open_buffer(buf)
    end
end

-- Whether writing the buffer over its file loses nothing of another's.
local function file_is_known(buf, path, common, reported)
    local disk = disk_text(path)
    return disk == nil or disk == common or disk == shared_text(buf) or vim.tbl_contains(reported or {}, disk)
end

local function remove_dead_journals(buf)
    for _, journal in ipairs(dead_journals[buf] or {}) do
        os.remove(journal)
    end
    dead_journals[buf] = nil
end

local function not_saved(buf, why)
    vim.bo[buf].modified = true
    vim.api.nvim_err_writeln(("TeamTypeV: %s is not saved: %s"):format(vim.api.nvim_buf_get_name(buf), why))
end

-- Whether the client answers. If so, it has recorded all that was reported to it before.
local function client_answers(client)
    local answered = false
    local rpc = client.rpc
    -- No tab has this name, so the client refuses it at once, and does nothing else.
    rpc:send_request("save", { tab = "" }, function()
        answered = true
    end)
    vim.wait(PROBE_WAIT_MS, function()
        return answered or client.rpc ~= rpc
    end, 10)
    return answered
end

-- Asks the client to save. A client that ended, or does not answer, is replaced and asked once more.
-- Returns true, or nil, why not, whether the user interrupted, and whether the text is kept.
local function save_through_session(tab)
    local client = tab.client
    local has_restarted, n_differences = false, 0
    local function is_shared()
        return tabs[tab.buf] == tab
    end
    while is_shared() do
        report(tab)
        if tab.broken then
            return nil, why_broken(tab.broken), false, true
        end
        local rpc = client.rpc
        local answered, err = false, nil
        if rpc then
            rpc:send_request("save", { tab = tab.id, text = shared_text(tab.buf) }, function(e)
                answered, err, client.is_hung = true, e, false
            end)
            local _, code = vim.wait(client.is_hung and HUNG_WAIT_MS or SAVE_WAIT_MS, function()
                return answered or client.rpc ~= rpc or not is_shared()
            end, 10)
            if code == -2 then
                return nil, "interrupted", true
            end
        end
        if answered then
            if not err then
                return true
            end
            if not err.message:find("the texts differ", 1, true) or n_differences == 2 then
                return nil, err.message, false, is_shared()
            end
            -- The client has another text than the buffer, whatever made it so.
            n_differences = n_differences + 1
            report(tab, true)
        elseif is_shared() then
            if rpc and client.rpc == rpc then
                if client_answers(client) then
                    client.is_hung = true
                    return nil, "the TeamTypeV daemon does not answer", false, is_shared()
                end
                -- The next one resumes from what this one recorded.
                if client.pid then
                    vim.loop.kill(client.pid, "sigkill")
                end
            end
            if has_restarted then
                return nil, "`teamtypev client` does not answer", false, false
            end
            has_restarted = true
            vim.wait(RESTART_WAIT_MS, function()
                return not is_shared() or client.rpc ~= nil and client.rpc ~= rpc
            end, 10)
        end
    end
    return nil, "it is no longer shared"
end

-- 🧑 "their save just tells teamtype to write"
local function save(buf)
    local tab, gone = tabs[buf], unshared[buf]
    local path = vim.api.nvim_buf_get_name(buf)
    local forced = vim.v.cmdbang == 1
    vim.api.nvim_exec_autocmds("BufWritePre", { buffer = buf })
    local writable = vim.fn.getfperm(path) == "" or vim.fn.filewritable(path) == 1
    local drop = false
    -- Only the session writes a file that it shares, unless the user says `!`.
    if tab and tab.synced then
        if not writable and not forced then
            return not_saved(buf, "it is read-only (:w! writes it)")
        end
        local saved, why, interrupted, is_kept = save_through_session(tab)
        if saved then
            remove_dead_journals(buf)
            tab.common, tab.reported = shared_text(buf), {}
            local current = tab.tick == vim.api.nvim_buf_get_changedtick(buf)
            vim.bo[buf].modified = false
            if current then
                tab.tick = vim.api.nvim_buf_get_changedtick(buf)
            end
            vim.api.nvim_exec_autocmds("BufWritePost", { buffer = buf })
            return
        end
        if interrupted then
            return not_saved(buf, why)
        end
        if not forced then
            local kept = is_kept and ". What you typed is kept" or ""
            return not_saved(buf, why .. kept .. ". :w! writes the file anyway")
        end
        warn(("could not save, so Neovim writes %s itself and shares it anew: %s"):format(path, why))
        close(buf, false, true)
        tab, drop = nil, true
    end
    local common = tab and tab.common or gone and gone.common
    local reported = tab and tab.reported or gone and gone.reported
    if not forced and not file_is_known(buf, path, common, reported) then
        local question = ("%s has changed on disk. Overwrite it?"):format(path)
        if vim.fn.confirm(question, "&Yes\n&No", 2) ~= 1 then
            return not_saved(buf, "the file has changed on disk (:w! overwrites it)")
        end
    end
    local ok, err = pcall(vim.cmd, ("noautocmd write! %s"):format(vim.v.cmdarg))
    if not ok then
        return not_saved(buf, err)
    end
    if gone then
        gone.common, gone.reported = shared_text(buf), {}
    end
    remove_dead_journals(buf)
    vim.api.nvim_exec_autocmds("BufWritePost", { buffer = buf })
    if drop then
        open_buffer(buf)
    end
end

-- Writing the shared file goes through the session, which alone knows what others typed. Other paths
-- are written as usual.
local function guard_writes(buf)
    vim.api.nvim_clear_autocmds({ group = write_guards, buffer = buf })
    vim.api.nvim_create_autocmd({ "BufWriteCmd", "FileWriteCmd", "FileAppendCmd" }, {
        group = write_guards,
        buffer = buf,
        nested = true,
        callback = function(ev)
            local own = vim.fn.fnamemodify(ev.match, ":p") == vim.api.nvim_buf_get_name(buf)
            if own and ev.event == "BufWriteCmd" then
                return save(buf)
            end
            if own then
                return not_saved(buf, "a part of a shared file cannot be written over it")
            end
            vim.api.nvim_exec_autocmds("BufWritePre", { buffer = buf })
            -- The write Neovim would have done: `'[` and `']` hold its range.
            vim.cmd(
                ("noautocmd '[,']write%s %s %s%s"):format(
                    vim.v.cmdbang == 1 and "!" or "",
                    vim.v.cmdarg,
                    ev.event == "FileAppendCmd" and ">> " or "",
                    vim.fn.fnameescape(ev.match)
                )
            )
        end,
    })
end

local cursor_marks = vim.api.nvim_create_namespace("TeamtypevOwnCursor")

-- A line that others put exactly at a cursor in column 0 goes before it, so that what is typed next does not
-- join that line. Neovim does so itself, but not for the cursor of the current window in insert mode.
-- Returns, by window, a mark that stays with the text of each cursor that this concerns.
local function cursors_to_keep(buf, delta)
    local marks = {}
    for _, win in ipairs(vim.fn.win_findbuf(buf)) do
        local row, column = unpack(vim.api.nvim_win_get_cursor(win))
        for _, change in ipairs(delta) do
            local from, to = change.range.start, change.range["end"]
            if
                column == 0
                and from.line == row - 1
                and from.character == 0
                and to.line == from.line
                and to.character == 0
                and change.replacement:sub(-1) == "\n"
            then
                marks[win] = vim.api.nvim_buf_set_extmark(buf, cursor_marks, row - 1, 0, {})
            end
        end
    end
    return marks
end

local function apply_patch(tab, patch)
    local buf = tab.buf
    if vim.api.nvim_buf_get_changedtick(buf) ~= tab.tick then
        -- The daemon sends the patch again after the report.
        return report(tab)
    end
    -- A buffer that is not UTF-8 has unreported typing: the patch would not fit.
    if patch.turn ~= tab.turn or tab.broken then
        return
    end
    if vim.bo[buf].bomb then
        for _, change in ipairs(patch.delta) do
            for _, position in ipairs({ change.range.start, change.range["end"] }) do
                if position.line == 0 then
                    position.character = math.max(position.character - 1, 0)
                end
            end
        end
    end
    local modified, fileformat = vim.bo[buf].modified, vim.bo[buf].fileformat
    local marked, cursors = pcall(cursors_to_keep, buf, patch.delta)
    if not marked then
        debug("could not mark cursors: " .. cursors)
        cursors = {}
    end
    -- No autocommand of another plugin may change the text in the middle of a patch, or keep it from being
    -- finished. Restoring 'eventignore' fires `OptionSet`, which may fail after the value is set.
    local ignored = vim.o.eventignore
    vim.o.eventignore = "all"
    local before = shared_text(buf)
    tab.landing = true
    local ran, applied, reason = pcall(changetracker.apply_delta, buf, patch.delta)
    if not ran then
        -- A failure puts the old text back: another text means that the patch is in.
        applied, reason = shared_text(buf) ~= before, applied
    end
    if applied then
        -- The daemon writes what others typed: it is nothing of this user's to save. (Before the tick is
        -- taken, as this changes it.)
        vim.bo[buf].modified = modified
    end
    pcall(function()
        vim.o.eventignore = ignored
    end)
    if applied then
        tab.n_failures, tab.seen = 0, tab.seen + 1
        tab.tick = vim.api.nvim_buf_get_changedtick(buf)
        -- The daemon saved all it was given before it made the patch: nothing older comes again.
        tab.common, tab.reported = shared_text(buf), {}
    end
    -- Before `applied` is sent: an error there must not stop the reports for good. The tick is that of the patch.
    tab.landing = false
    if applied then
        -- Said before anything else is done: whatever fails then, the daemon must not take the patch for typing.
        send(tab, "applied", { seen = tab.seen })
        if not tab.held[1] then
            tab.is_behind = false
            for userid, params in pairs(tab.cursors_behind) do
                pcall(cursor.set_cursor, params.uri, userid, params.name, params.ranges)
            end
            tab.cursors_behind = {}
        end
    end
    for win, mark in pairs(cursors) do
        local moved, why = pcall(function()
            local at = vim.api.nvim_buf_get_extmark_by_id(buf, cursor_marks, mark, {})
            if applied and at[1] then
                -- The mark may be after the last line, where no cursor can be.
                local row = math.min(at[1] + 1, vim.api.nvim_buf_line_count(buf))
                vim.api.nvim_win_set_cursor(win, { row, at[2] })
            end
        end)
        if not moved then
            debug("could not move a cursor: " .. why)
        end
    end
    vim.api.nvim_buf_clear_namespace(buf, cursor_marks, 0, -1)
    if applied then
        if vim.bo[buf].fileformat ~= fileformat then
            report(tab, true)
        end
        return
    end
    tab.n_failures = tab.n_failures + 1
    if tab.n_failures >= 5 then
        return stopped(tab, "a patch keeps failing: " .. tostring(reason))
    end
    -- Neovim may not allow a change right now.
    vim.defer_fn(function()
        report(tab, true)
    end, 200 * tab.n_failures)
end

-- Whether the user is in a blockwise insert, which the mode alone does not tell.
local in_block_insert = false

local END_COMPLETION = "<Plug>(TeamtypevEndCompletion)"

local function is_completing()
    return vim.api.nvim_get_mode().mode:find("^[iR]v?[cx]") ~= nil
end

-- Whether the patch changes nothing on the cursor line or above it, nor, while text is selected, on the line
-- where the selection starts or above it.
local function is_below_cursor(patch)
    local row = math.max(vim.api.nvim_win_get_cursor(0)[1], vim.fn.line("v"))
    for _, change in ipairs(patch.delta) do
        if change.range.start.line < row or change.range["end"].line < row then
            return false
        end
    end
    return true
end

-- Whether the patch must wait, as Neovim is in the middle of a command that remembers a line number of the
-- buffer, so that a line that others add or remove above would make it change the wrong text. In modes in
-- which Neovim waits for a key and runs no callbacks, such as after `r`, there is nothing to do.
local function must_wait(buf, patch)
    if buf ~= vim.api.nvim_get_current_buf() then
        return false
    end
    local mode = vim.api.nvim_get_mode().mode
    return in_block_insert
        or mode:find("^no") ~= nil -- an operator waits for its motion
        or mode:find("^c") ~= nil -- the command line, which may name lines
        or mode == "r?" -- `:s///c` asks
        -- A selection, visual or select, of characters, lines or a block.
        or (is_completing() or mode:find("^[vVsS\22\19]") ~= nil) and not is_below_cursor(patch)
end

-- A menu in which nothing is chosen, as one that opened by itself while the user types.
local function has_unused_menu()
    return is_completing() and vim.fn.pumvisible() == 1 and vim.fn.complete_info({ "selected" }).selected == -1
end

-- Applies the patches that wait, as far as the user's command allows. A menu that nothing is chosen from is
-- ended after a while: one that opens by itself would else hide others' text for as long as the user types.
local function apply_held(tab)
    while tab.held[1] and tabs[tab.buf] == tab and vim.api.nvim_buf_is_loaded(tab.buf) do
        if must_wait(tab.buf, tab.held[1]) then
            tab.held_since = tab.held_since or vim.loop.now()
            if vim.loop.now() - tab.held_since >= MENU_WAIT_MS and has_unused_menu() then
                -- Before what the user has typed, and decided only when it is reached.
                local keys = vim.api.nvim_replace_termcodes(END_COMPLETION, true, false, true)
                vim.api.nvim_feedkeys(keys, "mi", false)
            end
            return
        end
        tab.held_since = nil
        apply_patch(tab, table.remove(tab.held, 1))
    end
end

local function apply_all_held()
    for _, tab in pairs(tabs) do
        apply_held(tab)
    end
end

-- What `END_COMPLETION` types: end the completion, keeping the text, and apply what waits before the next
-- key that the user has typed opens another menu.
local function end_completion()
    if has_unused_menu() then
        return "<C-x><C-z><Cmd>lua require('teamtypev').apply_held()<CR>"
    end
    return ""
end

-- Events tell when a command ends; this is in case one does not.
local function watch_held(tab)
    if tab.held[1] and not tab.is_watched then
        tab.is_watched = true
        vim.defer_fn(function()
            tab.is_watched = false
            apply_held(tab)
            if tabs[tab.buf] == tab then
                watch_held(tab)
            end
        end, HELD_POLL_MS)
    end
end

local function send_cursor(tab, ranges)
    if tabs[tab.buf] == tab and tab.synced then
        -- The position is one in the new text.
        report(tab)
        send(tab, "cursor", { ranges = ranges })
    end
end

local function on_opened(tab)
    local buf = tab.buf
    if not tab.synced then
        tab.synced, tab.autoread = true, vim.bo[buf].autoread
        -- Without a local value the global one applies, so set it always: since 0.13, Neovim watches such
        -- files itself.
        vim.bo[buf].autoread = false
        -- Set while the daemon shares the buffer, for status lines and scripts.
        vim.b[buf].teamtypev = true
        guard_writes(buf)
        cursor.track_cursor(buf, function(ranges)
            send_cursor(tab, ranges)
        end)
    end
    unshared[buf] = nil
    debug("Tracking Edits")
    -- Neovim counts `changedtick` up once more after `BufRead`: that alone is nothing to report.
    if tab.opened_with == shared_text(buf) then
        tab.tick = vim.api.nvim_buf_get_changedtick(buf)
    end
    tab.opened_with = nil
    report(tab)
end

-- Names the first lines of `copy` that `file` lacks.
local function missing_lines(copy, file)
    local there, missing = {}, {}
    for _, line in ipairs(vim.split(disk_text(file) or "", "\n", { plain = true })) do
        there[line] = true
    end
    for _, line in ipairs(vim.split(disk_text(copy) or "", "\n", { plain = true })) do
        if line ~= "" and not there[line] then
            table.insert(missing, "\n  " .. line)
        end
    end
    if #missing == 0 then
        return ""
    end
    return ". Not in the file:"
        .. table.concat(missing, "", 1, math.min(#missing, 3))
        .. (#missing > 3 and ("\n  and %d more lines"):format(#missing - 3) or "")
end

local function on_notification(client, method, params)
    if method == "cursor" then
        local tab = tabs[vim.uri_to_bufnr(params.uri)]
        if tab and tab.is_behind then
            tab.cursors_behind[params.userid] = params
        else
            cursor.set_cursor(params.uri, params.userid, params.name, params.ranges)
        end
    elseif method == "connected" then
        if params.why then
            warn(params.why)
        elseif params.up then
            client.down = false
            for buf in pairs(unshared) do
                share_again(buf)
            end
        else
            client.down = true
            for _, tab in pairs(tabs) do
                if tab.client == client and tab.synced then
                    vim.notify("TeamTypeV offline. What you type is shared once a daemon runs; saving still works.")
                    break
                end
            end
        end
    elseif method == "copied" then
        local file = vim.uri_to_fname(params.uri)
        warn(
            ("What an ended Neovim had typed into %s was not put into it, as the file has changed since: it is in %s%s"):format(
                file,
                params.file,
                missing_lines(params.file, file)
            )
        )
    else
        for _, tab in pairs(tabs) do
            if tab.id == params.tab and tab.client == client and vim.api.nvim_buf_is_loaded(tab.buf) then
                if method == "opened" then
                    on_opened(tab)
                elseif method == "patch" then
                    tab.is_behind = true
                    table.insert(tab.held, params)
                    apply_held(tab)
                    watch_held(tab)
                elseif method == "resend" then
                    report(tab, true)
                elseif method == "stopped" then
                    stopped(tab, params.why)
                end
                return
            end
        end
    end
end

local function tabs_of(client)
    return vim.tbl_filter(function(tab)
        return tab.client == client
    end, vim.tbl_values(tabs))
end

local function remove_client(client)
    for i, c in ipairs(clients) do
        if c == client then
            table.remove(clients, i)
            return
        end
    end
end

local start_client

local function client_ended(client)
    client.rpc = nil
    if vim.v.exiting ~= vim.NIL then
        return
    end
    local open = tabs_of(client)
    for _, tab in ipairs(open) do
        -- They count as not applied: the next client sends what the buffer lacks.
        tab.held = {}
    end
    client.restarts = vim.tbl_filter(function(at)
        return vim.loop.now() - at < 60000
    end, client.restarts)
    table.insert(client.restarts, vim.loop.now())
    local why
    if not client.answered then
        why = "`teamtypev client --session` did not start: update TeamTypeV"
    elseif #client.restarts > 3 then
        why = "`teamtypev client` keeps ending"
    end
    if why or #open == 0 then
        for _, tab in ipairs(open) do
            dead_journals[tab.buf] = dead_journals[tab.buf] or {}
            table.insert(dead_journals[tab.buf], client.root_dir .. "/.teamtypev/tabs/" .. tab.id)
            stopped(tab, why)
        end
        remove_client(client)
        return
    end
    vim.notify(("TeamTypeV: the client in %s ended; starting it again"):format(client.root_dir))
    start_client(client)
    if not client.rpc then
        return
    end
    for _, tab in ipairs(open) do
        if tab.opened_with then
            send_open(tab, tab.opened_with)
        elseif tab.broken then
            -- Said once the buffer is mended.
            tab.resume_due = true
        else
            -- The text holds all that was not reported.
            tab.tick = vim.api.nvim_buf_get_changedtick(tab.buf)
            send_open(tab, shared_text(tab.buf), { turn = tab.turn, seen = tab.seen })
        end
    end
end

function start_client(client)
    local rpc
    local cmd = vim.deepcopy(client.cmd)
    if #cmd > 0 and not vim.tbl_contains(cmd, "--session") then
        table.insert(cmd, "--session")
    end
    client.answered = false
    rpc = connection.connect(cmd, client.root_dir, {
        notification = function(method, params)
            if client.rpc == rpc then
                on_notification(client, method, params)
            end
        end,
        on_error = function(code, ...)
            print("TeamTypeV connection error: ", code, vim.inspect({ ... }))
        end,
        on_exit = vim.schedule_wrap(function(code, signal)
            debug(("the client ended with code %s, signal %s"):format(code, signal))
            if client.rpc == rpc then
                client_ended(client)
            end
        end),
    })
    client.rpc = rpc
    if rpc then
        rpc:send_request("hello", { pid = vim.fn.getpid() }, function(err, result)
            client.answered = not err
            client.pid = result and result.pid
        end)
    end
end

local function find_or_create_client(config_name, root_dir)
    for _, client in ipairs(clients) do
        if client.name == config_name and client.root_dir == root_dir then
            return client
        end
    end
    local client = { name = config_name, root_dir = root_dir, cmd = configurations[config_name].cfg.cmd, restarts = {} }
    start_client(client)
    if client.rpc then
        table.insert(clients, client)
        return client
    end
end

local function activate_config_for_buffer(config_name, buf_nr, root_dir)
    if tabs[buf_nr] then
        return
    end
    local client = find_or_create_client(config_name, root_dir)
    if not client then
        return
    end

    -- Neovim enables eol for an empty file, but we do use this option values
    -- assuming there's a trailing newline iff eol is true.
    local filename = vim.api.nvim_buf_get_name(buf_nr)
    if vim.fn.getfsize(filename) == 0 then
        vim.bo[buf_nr].eol = false
    end

    -- Ensure that the file exists on disk before we "open" it in the daemon,
    -- to prevent a warning that the file has been created externally (W13).
    -- This resolves issue #92.
    if string.find(vim.uri_from_bufnr(buf_nr), "file://") == 1 and not vim.loop.fs_stat(filename) then
        vim.api.nvim_buf_call(buf_nr, function()
            pcall(vim.cmd, "silent write")
        end)
        if vim.fn.getfsize(filename) == 0 then
            vim.bo[buf_nr].eol = false
        end
    end

    open_tab(client, buf_nr)
end

function open_buffer(buf_nr)
    local buf_name = vim.api.nvim_buf_get_name(buf_nr)

    -- Early return to avoid unnamed buffers such as diagnostics
    -- Resolves #491
    if buf_name == "" then
        return
    end

    for name, server in pairs(configurations) do
        if server.enabled then
            if server.cfg.root_dir then
                server.cfg.root_dir(buf_nr, function(root_dir)
                    activate_config_for_buffer(name, buf_nr, root_dir)
                end)
            elseif server.cfg.root_markers then
                local uri = vim.uri_from_bufnr(buf_nr)
                if string.find(uri, "file://") == 1 then
                    local root_dir = helpers.find_directory(buf_name, server.cfg.root_markers)
                    if root_dir then
                        activate_config_for_buffer(name, buf_nr, root_dir)
                    end
                else
                    debug(
                        "Did not activate '"
                            .. name
                            .. "' configuration for non-file buffer despite having a `root_markers` configured."
                    )
                end
            end
        end
    end
end

local function on_buffer_open(ev)
    -- Read again before the daemon had it: the text of `open` is not what the buffer came from anymore.
    if tabs[ev.buf] and not tabs[ev.buf].synced then
        close(ev.buf, false)
    end
    open_buffer(ev.buf)
end

-- Neovim wrote a file itself that is not shared.
local function on_written(ev)
    local tab = tabs[ev.buf]
    if tab and not tab.synced and not vim.bo[ev.buf].modified then
        -- Accepted now, `open` would be taken for the older text of the file.
        close(ev.buf, false)
        open_buffer(ev.buf)
    elseif unshared[ev.buf] then
        share_again(ev.buf)
    end
end

-- `:saveas` and `:file` give the buffer another file. The old one is closed under its old name, and the
-- new one opened once the command is done, so that `:saveas` writes it itself.
local renaming = {}

local function on_rename_start(ev)
    if tabs[ev.buf] or unshared[ev.buf] then
        close(ev.buf, false)
        renaming[ev.buf] = true
    end
end

local function on_rename_end(ev)
    if renaming[ev.buf] then
        renaming[ev.buf] = nil
        vim.schedule(function()
            if vim.api.nvim_buf_is_loaded(ev.buf) then
                open_buffer(ev.buf)
            end
        end)
    end
end

-- A buffer that goes away with unsaved changes was told to drop them, unless a signal ends Neovim.
local function discards(buf)
    return vim.bo[buf].modified and vim.v.dying == 0
end

local function on_quit()
    for buf in pairs(tabs) do
        close(buf, discards(buf))
    end
    -- Neovim must not end before all that it sent is in the pipe: wait for an answer to the last of it.
    local waiting = 0
    for _, client in ipairs(clients) do
        if client.rpc then
            waiting = waiting + 1
            client.rpc:send_request("hello", { pid = vim.fn.getpid() }, function()
                waiting = waiting - 1
            end)
        end
    end
    vim.wait(QUIT_WAIT_MS, function()
        return waiting <= 0
    end, 10)
end

local function print_info()
    if #clients == 0 then
        print("Not connected to any TeamTypeV daemon.")
        return
    end

    local result = "Clients:\n\n"

    for _, client in ipairs(clients) do
        result = result .. "\"" .. client.name .. "\" in '" .. client.root_dir .. "'\n"
    end

    result = result .. "\nCursors:\n\n" .. cursor.list_cursors()

    print(result)
end

M.apply_held = apply_all_held

local function activate_plugin()
    vim.keymap.set("i", END_COMPLETION, end_completion, { expr = true })
    vim.api.nvim_create_autocmd({ "BufRead", "BufNewFile" }, { callback = on_buffer_open })
    vim.api.nvim_create_autocmd("BufUnload", {
        callback = function(ev)
            close(ev.buf, discards(ev.buf))
        end,
    })
    vim.api.nvim_create_autocmd("VimLeavePre", { callback = on_quit })
    vim.api.nvim_create_autocmd("BufWritePost", { callback = on_written })
    vim.api.nvim_create_autocmd("BufFilePre", { callback = on_rename_start })
    vim.api.nvim_create_autocmd("BufFilePost", { callback = on_rename_end })

    vim.api.nvim_create_autocmd("ModeChanged", {
        pattern = { "\22*:i*", "\19*:i*" },
        callback = function()
            in_block_insert = true
        end,
    })
    vim.api.nvim_create_autocmd("ModeChanged", {
        pattern = "*:n",
        callback = function()
            in_block_insert = false
        end,
    })
    -- After the event, the mode is still the old one.
    vim.api.nvim_create_autocmd({ "ModeChanged", "CmdlineLeave", "CompleteDone" }, {
        callback = vim.schedule_wrap(apply_all_held),
    })

    -- 'fileformat', 'endofline' and 'bomb' change the text without changing any line.
    vim.api.nvim_create_autocmd("OptionSet", {
        pattern = { "fileformat", "endofline", "bomb" },
        callback = function()
            local tab = tabs[vim.api.nvim_get_current_buf()]
            if tab then
                report(tab, true)
            end
        end,
    })

    -- The daemon writes shared files, so Neovim must not reload them or ask. Other files get Neovim's default.
    vim.api.nvim_create_autocmd("FileChangedShell", {
        callback = function(ev)
            if tabs[ev.buf] and tabs[ev.buf].synced then
                return
            end
            vim.v.fcs_choice = "ask"
        end,
    })

    vim.api.nvim_create_user_command("TeamtypevInfo", print_info, {})
    vim.api.nvim_create_user_command("TeamtypevJumpToCursor", cursor.jump_to_cursor, {})
    vim.api.nvim_create_user_command("TeamtypevFollow", cursor.follow_cursor, {})
end

activate_plugin()

return M
