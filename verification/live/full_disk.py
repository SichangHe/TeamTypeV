#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 TeamTypeV contributors
#
# SPDX-License-Identifier: AGPL-3.0-or-later
"""A joiner's daemon cannot save for longer than Emacs waits for an answer by default, 10 s. Nobody
gets what it could not save. Emacs opens a file meanwhile, and shares it afterwards. Run by
`whole_product.py`; does nothing without Emacs.
"""

import asyncio
from pathlib import Path

from chaos import CLOSED_FILES, OPEN_FILES, Chaos
from editors import EMACS, Emacs, settle, type_line_in_nvim

NAME = OPEN_FILES[1]
CANNOT_SAVE_S = 12


async def play(world: Chaos, emacs: Emacs) -> None:
    await world.setup_folders()
    await world.start_editor("a")
    await emacs.start([OPEN_FILES[0]])

    # The saved document cannot be added to (a folder is in its place) nor replaced.
    metadata = world.work / "b" / ".teamtypev"
    _ = (metadata / "doc").rename(world.work / "doc")
    (metadata / "doc").mkdir()
    metadata.chmod(0o500)
    await world.edit_from_outside("b", CLOSED_FILES[0])
    log = world.work / "b.log"
    await world.until("a save to fail", lambda: "Could not save the shared document" in log.read_text())

    _ = await emacs.eval(f'(progn (find-file "{emacs.path(NAME)}") t)')
    await emacs.type_line(NAME)
    await type_line_in_nvim(world, "a", NAME)
    await asyncio.sleep(CANNOT_SAVE_S)
    assert await emacs.in_file(NAME, "teamtypev--synced") == "nil", "saving works"
    unsaved = [line for line in world.present if line.startswith("b-")]
    assert len(unsaved) == 2
    everything = "".join(world.text("a", name) for name in OPEN_FILES + CLOSED_FILES)
    assert not any(line in everything for line in unsaved), "a got what b could not save"

    metadata.chmod(0o700)
    await emacs.until_shared(NAME)
    await emacs.type_line(NAME)
    await type_line_in_nvim(world, "a", NAME)
    await settle(world, emacs, "saving works again")
    await emacs.close()


async def main() -> None:
    world = Chaos(Path.cwd() / "w", seed=0, n_people=2, settle_limit_s=30)
    world.work.mkdir()
    try:
        await play(world, Emacs(world, "b"))
    except (AssertionError, RuntimeError) as error:
        raise SystemExit(f"FAIL: {error}") from None
    finally:
        await world.close()


if __name__ == "__main__" and EMACS:
    asyncio.run(main())
