-- SPDX-FileCopyrightText: 2025 blinry <mail@blinry.org>
-- SPDX-FileCopyrightText: 2025 zormit <nt4u@kpvn.de>
--
-- SPDX-License-Identifier: AGPL-3.0-or-later

local changetracker = require("teamtypev.changetracker")
local connection = require("teamtypev.connection")
local cursor = require("teamtypev.cursor")
local debug = require("teamtypev.logging").debug
local helpers = require("teamtypev.helpers")

local M = {}

-- Registry of possible configurations.
local configurations = {}

-- The active clients. Each client has:
-- name: The name of the configuration (available options: the keys in the above dictionary)
-- files: a registry of files that are synced
-- root_dir: the root directory
-- connection: a JSON-RPC connection
-- buffers: list of attached buffers
-- sessions: the last `open` of each attached buffer
-- waiting: files to share that no daemon answered for yet, as buffer -> the text last read or saved. Until
--     then they are ordinary files that Neovim writes. Every opened file is in here, in `sessions` or in
--     `files`, whatever happens to the connection, unless the daemon refused it.
local clients = {}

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
    if #clients == 0 then
        return ""
    end

    for _, client in ipairs(clients) do
        if next(client.waiting) then
            return "TeamTypeV: offline"
        end
        for _, state in pairs(client.files) do
            if state.pending then
                return "TeamTypeV: offline"
            end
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

-- The state of the file shown in `bufnr`, if `uri` names that buffer and the file is synced (the daemon
-- acknowledged `open` and the buffer was not closed since). Never creates buffers.
local function find_file_state(client, uri)
    local ok, fname = pcall(vim.uri_to_fname, uri)
    for bufnr, state in pairs(client.files) do
        if
            state.uri == uri or (ok and vim.api.nvim_buf_is_valid(bufnr) and vim.api.nvim_buf_get_name(bufnr) == fname)
        then
            return bufnr, state
        end
    end
end

-- Stops sharing a buffer that cannot be kept in step with the daemon. Its text stays, and writing it
-- stays a no-op, so that it cannot overwrite what others typed.
local function give_up(client, bufnr, state, why)
    state.pending, state.gave_up = {}, true
    client.connection:send_notification("close", { uri = state.uri })
    vim.bo[bufnr].modified = true
    vim.notify(
        ("TeamTypeV stopped sharing %s: %s. Copy what you need, then reload it with :edit!"):format(state.uri, why),
        vim.log.levels.ERROR
    )
end

-- Take an operation from the daemon and apply it to the editor.
--
-- Protocol: `daemon_revision` counts the daemon operations applied, `editor_revision` our own operations sent.
-- An edit is applied iff its revision equals `editor_revision`; otherwise the daemon will send a transformed one.
-- An edit that cannot be applied is answered with an empty delta (counted as our own operation), so that
-- the daemon's idea of what we applied stays right.
local function process_operation_for_editor(client, method, parameters)
    if method == "edit" then
        -- Edits for files without synced state (not yet acknowledged, or closed) belong to no live session: drop them.
        local bufnr, state = find_file_state(client, parameters.uri)
        if state == nil or state.pending then
            debug("Ignoring edit for a file that is not synced: " .. tostring(parameters.uri))
            return
        end

        -- Check if operation is up-to-date to our content.
        -- If it's not, ignore it! The daemon will send a transformed one later.
        if parameters.revision == state.editor_revision then
            local applied, reason = changetracker.apply_delta(bufnr, parameters.delta)
            if applied then
                state.daemon_revision = state.daemon_revision + 1
                state.confirmed = changetracker.get_all_lines_respecting_eol(bufnr)
                state.n_failures = 0
            else
                vim.api.nvim_err_writeln("[teamtypev] Could not apply an edit from the daemon: " .. tostring(reason))
                -- The daemon sends the edit again after the empty one.
                state.n_failures = state.n_failures + 1
                if state.n_failures < 3 then
                    state.send({}, changetracker.get_all_lines_respecting_eol(bufnr))
                else
                    give_up(client, bufnr, state, "an edit from the daemon keeps failing")
                end
            end
        end
    elseif method == "cursor" then
        cursor.set_cursor(parameters.uri, parameters.userid, parameters.name, parameters.ranges)
    else
        print("Unknown method: " .. method)
    end
end

-- Disabling 'autoread' prevents Neovim from reloading the file when it changes externally,
-- but only in the case where the buffer hasn't been modified in Neovim already.
-- For the conflicting case, we prevent a popup dialog by setting the FileChangedShell autocommand below.
-- Without a local value the option reads as nil and the global one applies, so set it always: since 0.13,
-- Neovim watches such files itself, and its reload detaches our change listener.
local function ensure_autoread_is_off(buf)
    vim.bo[buf].autoread = false
end

local write_guards = vim.api.nvim_create_augroup("TeamtypevWriteGuard", {})

-- In teamtypev-enabled buffers, "writing" is no longer a concept. We also want to avoid error messages
-- when the file has changed on disk, so make writing the shared file a no-op. Other paths are written.
local function disable_writing(buf)
    vim.api.nvim_clear_autocmds({ group = write_guards, buffer = buf })
    return vim.api.nvim_create_autocmd({ "BufWriteCmd", "FileWriteCmd", "FileAppendCmd" }, {
        group = write_guards,
        buffer = buf,
        callback = function(ev)
            -- Trigger this autocommand so that plugins like autoformatters still work.
            vim.api.nvim_exec_autocmds("BufWritePre", {
                buffer = buf,
            })
            if vim.fn.fnamemodify(ev.match, ":p") ~= vim.api.nvim_buf_get_name(buf) then
                -- The write Neovim would have done: `'[` and `']` hold its range.
                vim.cmd(
                    ("noautocmd '[,']write%s %s %s%s"):format(
                        vim.v.cmdbang == 1 and "!" or "",
                        vim.v.cmdarg,
                        ev.event == "FileAppendCmd" and ">> " or "",
                        vim.fn.fnameescape(ev.match)
                    )
                )
            end
        end,
    })
end

-- Merges what was typed while the connection was gone, once it is back.
-- Opens the file again from `state.base`, a text the daemon knew, and replays what was typed since.
local function resume(client, buf, state, rpc)
    local params = { uri = state.uri, content = table.concat(state.base, "\n"), daemonWrites = true }
    rpc:send_request("open", params, function()
        if client.connection ~= rpc or client.files[buf] ~= state then
            return
        end
        local pending = state.pending
        state.confirmed = state.base
        state.pending, state.base = nil, nil
        state.editor_revision, state.daemon_revision = 0, 0
        state.recovering = state.recovering and #pending > 0
        for _, change in ipairs(pending) do
            state.send(change.delta, change.lines)
        end
    end, function(err)
        if err.message == "Git is running; retry opening when the command finishes" then
            vim.defer_fn(function()
                if client.connection == rpc and client.files[buf] == state and state.pending then
                    resume(client, buf, state, rpc)
                end
            end, 2000)
        end
    end)
end

-- The daemon rejected an edit and forgot the file: open it again from the last text it acknowledged.
local function recover(client, bufnr, state, why)
    if state.recovering then
        give_up(client, bufnr, state, why)
        return
    end
    vim.notify(
        ("TeamTypeV: the daemon rejected an edit of %s (%s). Reopening it."):format(state.uri, why),
        vim.log.levels.WARN
    )
    local lines = changetracker.get_all_lines_respecting_eol(bufnr)
    local delta = changetracker.delta_between(state.confirmed, lines)
    state.recovering = true
    state.base, state.pending = state.confirmed, delta and { { delta = delta, lines = lines } } or {}
    resume(client, bufnr, state, client.connection)
end

local function track_edits(client, bufnr, uri, initial_lines)
    local state = {
        uri = uri,
        -- Number of operations the daemon has made.
        daemon_revision = 0,
        -- Number of operations we have made.
        editor_revision = 0,
        -- The logical lines of the last text the daemon is known to know.
        confirmed = initial_lines,
        -- The edits since then, in order: sent, but not answered.
        unanswered = {},
        -- Edits from the daemon that failed in a row.
        n_failures = 0,
    }
    client.files[bufnr] = state

    function state.send(delta, lines)
        state.editor_revision = state.editor_revision + 1
        local rpc = client.connection
        table.insert(state.unanswered, { delta = delta, lines = lines })
        vim.bo[bufnr].modified = true
        local params = { uri = uri, delta = delta, revision = state.daemon_revision }
        rpc:send_request("edit", params, function()
            if client.connection == rpc and client.files[bufnr] == state and not state.pending then
                state.confirmed, state.recovering = lines, false
                table.remove(state.unanswered, 1)
                if #state.unanswered == 0 then
                    vim.bo[bufnr].modified = false
                end
            end
        end, function(err)
            -- Later edits of a rejected one fail too, while `pending` is set.
            if client.connection == rpc and client.files[bufnr] == state and not state.pending then
                state.unanswered = {}
                recover(client, bufnr, state, err.message)
            end
        end)
    end

    changetracker.track_changes(bufnr, initial_lines, function(delta, lines)
        if state.pending then
            table.insert(state.pending, { delta = delta, lines = lines })
            vim.bo[bufnr].modified = true
        else
            state.send(delta, lines)
        end
    end, function()
        -- False once the file was closed (and maybe reopened): not part of this session anymore.
        return client.files[bufnr] == state
    end)
    cursor.track_cursor(bufnr, function(ranges)
        if client.files[bufnr] ~= state or state.pending then
            return
        end
        local params = { uri = uri, ranges = ranges }
        -- Even though it's not "needed" we're sending requests in this case
        -- to ensure we're processing/seeing potential errors.
        client.connection:send_request("cursor", params)
    end)
end

local function remove_client(client)
    for i, c in ipairs(clients) do
        if c == client then
            table.remove(clients, i)
            return
        end
    end
end

local function release_open_guard(buf, session)
    if session and session.guard then
        vim.api.nvim_del_autocmd(session.guard)
        session.guard = nil
        vim.bo[buf].autoread = session.autoread
    end
end

local function on_open_answer(client, buf_nr, uri, lines, session)
    -- The buffer may have been closed (or closed and reopened) while waiting for the daemon.
    if client.sessions[buf_nr] ~= session then
        return
    end
    if not vim.api.nvim_buf_is_loaded(buf_nr) or not vim.tbl_contains(client.buffers, buf_nr) then
        return
    end
    debug("Tracking Edits")
    track_edits(client, buf_nr, uri, lines)
end

-- Opens a buffer in the daemon. `lines` is the text of its file; the buffer may have more, which is sent then.
local function share(client, buf_nr, lines)
    table.insert(client.buffers, buf_nr)
    local uri = vim.uri_from_bufnr(buf_nr)
    -- A fresh object per `open` request: the answer to an older request (the buffer was closed and reopened
    -- meanwhile) must not start the current session, since the daemon's edits for the old session arrive
    -- before the answer to the new `open`, and only then are they dropped.
    local session = { lines = lines, autoread = vim.bo[buf_nr].autoread }
    client.sessions[buf_nr] = session

    -- A disk write here would let the watcher import the same text that track_edits sends on open.
    ensure_autoread_is_off(buf_nr)
    session.guard = disable_writing(buf_nr)
    local function release()
        release_open_guard(buf_nr, session)
    end
    client.connection:send_request("daemonWriter", { check = true }, function()
        if client.sessions[buf_nr] ~= session then
            return
        end
        local content = table.concat(lines, "\n")
        client.connection:send_request("open", { uri = uri, content = content, daemonWrites = true }, function()
            session.guard, session.lines = nil, nil
            on_open_answer(client, buf_nr, uri, lines, session)
        end, release)
    end, release)
end

local function connect(client)
    local rpc
    local function disconnected()
        if client.connection ~= rpc then
            return
        end
        client.connection = nil
        for buf, session in pairs(client.sessions) do
            if session.guard then
                -- Killed before it answered `open`: what was typed since is only in the buffer.
                client.waiting[buf] = session.lines
                release_open_guard(buf, session)
            end
        end
        client.sessions = {}
        for _, state in pairs(client.files) do
            if not state.pending then
                -- Not from the text of the buffer: the daemon would take out of it what it lacks. An edit that it
                -- saved, but was killed before it could answer, is there twice afterwards.
                state.base, state.pending, state.unanswered = state.confirmed, state.unanswered, {}
            end
        end
        for i = #client.buffers, 1, -1 do
            if not client.files[client.buffers[i]] then
                table.remove(client.buffers, i)
            end
        end
        local has_files = next(client.files) ~= nil
        if not has_files and (not next(client.waiting) or not rpc) then
            remove_client(client)
            return
        end
        if not client.retry_ms then
            if has_files then
                vim.notify("TeamTypeV offline. Keep buffers open until edits sync.", vim.log.levels.WARN)
            else
                vim.notify("TeamTypeV unavailable in " .. client.root_dir .. ". Files are shared once it runs.")
            end
        end
        client.retry_ms = math.min((client.retry_ms or 500) * 2, 15000)
        vim.defer_fn(function()
            if next(client.files) or next(client.waiting) then
                connect(client)
            else
                remove_client(client)
            end
        end, client.retry_ms)
    end
    rpc = connection.connect(configurations[client.name].cfg.cmd, client.root_dir, {
        notification = function(m, p)
            if client.connection == rpc then
                process_operation_for_editor(client, m, p)
            end
        end,
        on_error = function(code, ...)
            print("TeamTypeV connection error: ", code, vim.inspect({ ... }))
        end,
        on_exit = vim.schedule_wrap(disconnected),
    })
    client.connection = rpc
    if not rpc then
        disconnected()
    elseif client.retry_ms then
        rpc:send_request("daemonWriter", { check = true }, function()
            if client.connection == rpc then
                client.retry_ms = nil
                for buf, state in pairs(client.files) do
                    if not state.gave_up then
                        resume(client, buf, state, rpc)
                    end
                end
                local waiting = client.waiting
                client.waiting = {}
                for buf, lines in pairs(waiting) do
                    share(client, buf, lines)
                end
            end
        end)
    end
end

local function find_or_create_client(config_name, root_dir)
    for _, client in ipairs(clients) do
        if client.name == config_name and client.root_dir == root_dir then
            return client
        end
    end
    local client = { name = config_name, root_dir = root_dir, files = {}, sessions = {}, buffers = {}, waiting = {} }
    table.insert(clients, client)
    connect(client)
    return client
end

local function activate_config_for_buffer(config_name, buf_nr, root_dir)
    local client = find_or_create_client(config_name, root_dir)
    if vim.tbl_contains(client.buffers, buf_nr) then
        -- Already tracked (e.g. the file was re-read with `:edit!`): tracking it twice would send every edit twice.
        return
    end

    -- Neovim enables eol for an empty file, but we do use this option values
    -- assuming there's a trailing newline iff eol is true.
    local filename = vim.api.nvim_buf_get_name(buf_nr)
    if vim.fn.getfsize(filename) == 0 then
        vim.bo[buf_nr].eol = false
    end

    local lines = changetracker.get_all_lines_respecting_eol(buf_nr)

    -- Ensure that the file exists on disk before we "open" it in the daemon,
    -- to prevent a warning that the file has been created externally (W13).
    -- This resolves issue #92.
    if string.find(vim.uri_from_bufnr(buf_nr), "file://") == 1 and vim.fn.filereadable(filename) == 0 then
        vim.api.nvim_buf_call(buf_nr, function()
            vim.cmd("silent write")
        end)
        if vim.fn.getfsize(filename) == 0 then
            lines = { "" }
        end
    end

    if client.connection and not client.retry_ms then
        share(client, buf_nr, lines)
    elseif vim.tbl_contains(clients, client) then
        client.waiting[buf_nr] = lines
    end
end

local function open_buffer(buf_nr)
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

local function on_buffer_open()
    open_buffer(tonumber(vim.fn.expand("<abuf>")))
end

-- Ends the sharing of a buffer. Returns whether it was shared.
local function close_buffer(buf_nr)
    local closed_file = vim.api.nvim_buf_get_name(buf_nr)

    if closed_file == "" then
        -- This is a temporary buffer without a name.
        return false
    end

    debug("close_buffer: " .. closed_file)

    local was_shared = false
    -- Find the correct client, and remove this buffer from it.
    for _, client in ipairs(clients) do
        if client.waiting[buf_nr] then
            was_shared = true
            client.waiting[buf_nr] = nil
        end
        for j, buffer in ipairs(client.buffers) do
            if buffer == buf_nr then
                was_shared = true
                vim.api.nvim_clear_autocmds({ group = write_guards, buffer = buf_nr })
                client.files[buf_nr] = nil
                local session = client.sessions[buf_nr]
                release_open_guard(buf_nr, session)
                if session then
                    vim.bo[buf_nr].autoread = session.autoread
                end
                client.sessions[buf_nr] = nil

                local uri = vim.uri_from_bufnr(buf_nr)
                if client.connection then
                    client.connection:send_notification("close", { uri = uri })
                end
                table.remove(client.buffers, j)
            end
        end
    end
    return was_shared
end

-- Neovim wrote a file that waits for the daemon: that is the text the daemon will find.
local function on_written(ev)
    for _, client in ipairs(clients) do
        if client.waiting[ev.buf] and not vim.bo[ev.buf].modified then
            client.waiting[ev.buf] = changetracker.get_all_lines_respecting_eol(ev.buf)
        end
    end
end

-- `:saveas` and `:file` give the buffer another file. The old one is closed under its old name, and the
-- new one opened once the command is done, so that `:saveas` writes it itself.
local renaming = {}

local function on_rename_start(ev)
    renaming[ev.buf] = close_buffer(ev.buf) or nil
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

local function activate_plugin()
    vim.api.nvim_create_autocmd({ "BufRead" }, { callback = on_buffer_open })
    vim.api.nvim_create_autocmd({ "BufNewFile" }, { callback = on_buffer_open })
    vim.api.nvim_create_autocmd("BufUnload", {
        callback = function()
            close_buffer(tonumber(vim.fn.expand("<abuf>")))
        end,
    })
    vim.api.nvim_create_autocmd("BufWritePost", { callback = on_written })
    vim.api.nvim_create_autocmd("BufFilePre", { callback = on_rename_start })
    vim.api.nvim_create_autocmd("BufFilePost", { callback = on_rename_end })

    -- This autocommand prevents that, when a file changes on disk while Neovim has the file open,
    -- it should not attempt to reload it. Related to issue #176. Other files get Neovim's default.
    vim.api.nvim_create_autocmd("FileChangedShell", {
        callback = function(ev)
            for _, client in ipairs(clients) do
                if vim.tbl_contains(client.buffers, ev.buf) then
                    return
                end
            end
            vim.v.fcs_choice = "ask"
        end,
    })

    vim.api.nvim_create_user_command("TeamtypevInfo", print_info, {})
    vim.api.nvim_create_user_command("TeamtypevJumpToCursor", cursor.jump_to_cursor, {})
    vim.api.nvim_create_user_command("TeamtypevFollow", cursor.follow_cursor, {})
end

activate_plugin()

-- For tests only.
M._internal = {
    on_open_answer = on_open_answer,
    process_operation_for_editor = process_operation_for_editor,
    track_edits = track_edits,
    connect = connect,
}

return M
