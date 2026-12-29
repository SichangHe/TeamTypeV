#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Sichang He
#
# SPDX-License-Identifier: AGPL-3.0-or-later
"""The sharer's Neovim is stopped (SIGSTOP) while another person pastes a lot and deletes it again. Everybody else must go on, and
Neovim must have everything once it runs again. Run by `whole_product.py`.

Exits with `EXPECTED_FAILURE` if only the first fails.
"""

import asyncio
import signal
import sys
from pathlib import Path

from chaos import OPEN_FILES, Chaos
from editors import settle, type_line_in_nvim
from whole_product import EXPECTED_FAILURE

NAME = OPEN_FILES[0]
N_PASTES = 40
N_PASTED_LINES = 400
"""Together 1.6 MB, more than what the socket and the pipe to an editor hold, about 0.5 MB."""
LIMIT_S = 30


async def play(world: Chaos) -> int:
    await world.setup_folders()
    for person in "ab":
        await world.start_editor(person)
    await type_line_in_nvim(world, "a", NAME)
    neovim = world.editors["a"]
    neovim.send_signal(signal.SIGSTOP)
    for _ in range(N_PASTES):
        done = await world.lua("b", f"""
            local lines = {{}}
            for i = 1, {N_PASTED_LINES} do lines[i] = string.rep("filler ", 14) end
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
            print(f"a, whose editor is stopped, does not sync: a line from {sender} is not at {receiver}")
            return EXPECTED_FAILURE

    neovim.send_signal(signal.SIGCONT)
    await settle(world, None, "Neovim runs again after others wrote while it was stopped")
    return 0


async def main() -> int:
    world = Chaos(Path.cwd() / "w", seed=0, n_people=2, settle_limit_s=LIMIT_S)
    world.work.mkdir()
    try:
        return await play(world)
    except (AssertionError, RuntimeError) as error:
        raise SystemExit(f"FAIL: {error}") from None
    finally:
        await world.close()


if __name__ == "__main__":
    sys.exit(asyncio.run(main()))
