-- SPDX-FileCopyrightText: 2025 blinry <mail@blinry.org>
-- SPDX-FileCopyrightText: 2025 zormit <nt4u@kpvn.de>
--
-- SPDX-License-Identifier: AGPL-3.0-or-later

local M = {}

-- A Connection represents an active JSON-RPC connection.
local Connection = {}

function Connection:send_notification(method, params)
    self.connection.notify(method, params)
end

-- `callback` gets the error, or nil.
function Connection:send_request(method, params, callback)
    self.connection.request(method, params, function(err)
        callback(err)
    end)
end

-- Start the client, and return a handle on the connection.
function M.connect(cmd, directory, dispatchers)
    local executable = cmd[1]
    if vim.fn.executable(executable) == 0 then
        vim.api.nvim_err_writeln(
            "Tried to connect to the TeamTypeV daemon, but `"
                .. executable
                .. "` executable was not found. Make sure that is in your PATH."
        )
        return nil
    end

    local connection
    local extra_spawn_params = { cwd = directory }

    if vim.version().api_level < 12 then
        -- In Neovim 0.9, the API was to pass the command and its parameters as two arguments.
        local params = {}
        for i = 2, #cmd do
            table.insert(params, cmd[i])
        end
        ---@diagnostic disable-next-line: redundant-parameter
        connection = vim.lsp.rpc.start(executable, params, dispatchers, extra_spawn_params)
    else
        -- While in Neovim 0.10, it is combined into one table.
        connection = vim.lsp.rpc.start(cmd, dispatchers, extra_spawn_params)
    end

    local result = { connection = connection }
    setmetatable(result, { __index = Connection })
    return result
end

return M
