#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Sichang He
#
# SPDX-License-Identifier: AGPL-3.0-or-later
"""The sharer's Neovim is stopped (SIGSTOP) while another person pastes a lot and deletes it again. Everybody else must go on, and
Neovim must have everything once it runs again.
What it missed while stopped, it gets joined, not as one change after another. Run by `whole_product.py`.
"""

import asyncio
import signal
from pathlib import Path

from chaos import OPEN_FILES, Chaos
from editors import settle, type_line_in_nvim

NAME = OPEN_FILES[0]
N_PASTES = 20
N_PASTED_LINES = 100
"""Together 1.2 MB on the way to an editor, where the pasted character takes 6 bytes (`\\u0001`); the socket and the pipe hold about
0.5 MB. In the document it is 0.2 MB: more is slow to delete there (`docs/past-problems`), and GitHub ran out of time."""
LIMIT_S = 30
N_MISSED = 100
"""Edits of 1 character each, made side by side while Neovim is stopped."""
MAX_CHANGES = 20
"""How often the text of Neovim may change to get them: 1 patch was on the way, and the rest is joined."""


async def play(world: Chaos) -> None:
    await world.setup_folders()
    for person in "ab":
        await world.start_editor(person)
    await type_line_in_nvim(world, "a", NAME)
    neovim = world.editors["a"]
    neovim.send_signal(signal.SIGSTOP)
    for _ in range(N_PASTES):
        done = await world.lua("b", f"""
            local lines = {{}}
            for i = 1, {N_PASTED_LINES} do lines[i] = string.rep(string.char(1), 98) end
            vim.api.nvim_buf_set_lines(vim.fn.bufnr("{NAME}"), 0, 0, true, lines)
            return "ok" """.replace("\n", " "))
        assert done is not None
        await asyncio.sleep(0.1)
    done = await world.lua("b", f"""vim.api.nvim_buf_set_lines(
        vim.fn.bufnr("{NAME}"), 0, {N_PASTES * N_PASTED_LINES}, true, {{}}) return "ok" """.replace("\n", " "))
    assert done is not None

    # By now a daemon that waits for its editor waits.
    await world.edit_from_outside("b", NAME)
    await world.edit_from_outside("a", OPEN_FILES[1])
    for sender, receiver, name in (("b", "a", NAME), ("a", "b", OPEN_FILES[1])):
        last = list(world.present)[-2 if sender == "b" else -1]
        try:
            await world.until(last, lambda: last in world.text(receiver, name), LIMIT_S)
        except RuntimeError:
            raise SystemExit(
                f"FAIL: a, whose editor is stopped, does not sync: a line from {sender} is not at {receiver}") from None

    neovim.send_signal(signal.SIGCONT)
    await settle(world, None, "Neovim runs again after others wrote while it was stopped")
    await miss_many(world)


async def miss_many(world: Chaos) -> None:
    neovim = world.editors["a"]
    tick = f"""return vim.api.nvim_buf_get_changedtick(vim.fn.bufnr("{NAME}"))"""
    before = await world.lua("a", tick)
    assert before is not None
    neovim.send_signal(signal.SIGSTOP)
    done = await world.lua("b", f"""local b = vim.fn.bufnr("{NAME}")
        for i = 0, {N_MISSED - 1} do vim.api.nvim_buf_set_text(b, 0, i, 0, i, {{ "z" }}) vim.wait(20) end
        return "ok" """.replace("\n", " "))
    assert done is not None
    async with asyncio.timeout(LIMIT_S):
        while "z" * N_MISSED not in world.text("a", NAME):
            await asyncio.sleep(0.1)
    await asyncio.sleep(1)
    neovim.send_signal(signal.SIGCONT)
    text = f"""return table.concat(vim.api.nvim_buf_get_lines(vim.fn.bufnr("{NAME}"), 0, -1, true), "|") """
    async with asyncio.timeout(LIMIT_S):
        while await world.lua("a", text) != await world.lua("b", text):
            await asyncio.sleep(0.1)
    after = await world.lua("a", tick)
    assert after is not None
    n_changes = int(after) - int(before)
    assert n_changes <= MAX_CHANGES, f"a's text changed {n_changes} times to get what it missed"


async def main() -> None:
    world = Chaos(Path.cwd() / "w", seed=0, n_people=2, settle_limit_s=LIMIT_S)
    world.work.mkdir()
    try:
        await play(world)
    except (AssertionError, RuntimeError) as error:
        raise SystemExit(f"FAIL: {error}") from None
    finally:
        await world.close()


if __name__ == "__main__":
    asyncio.run(main())
