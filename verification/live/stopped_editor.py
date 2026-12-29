#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Sichang He
#
# SPDX-License-Identifier: AGPL-3.0-or-later
"""The sharer's Neovim is stopped (SIGSTOP) while another person pastes a lot and deletes it again. Everybody else must go on, and
Neovim must have everything once it runs again. Run by `whole_product.py`.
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
