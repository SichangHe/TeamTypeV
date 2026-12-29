#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Sichang He
#
# SPDX-License-Identifier: AGPL-3.0-or-later
"""Files and folders are moved, made and deleted by other programs. The other person must see each of these alone: nothing else
changes afterwards that could make the daemon look again. Run by `whole_product.py`.
"""

import asyncio
import contextlib
import os
import shutil
import time
from collections.abc import Callable
from pathlib import Path

from chaos import Chaos

LIMIT_S = 3
QUIET_S = 0.6
"""Longer than the daemon goes on looking after a change."""


def files(folder: Path) -> dict[str, str]:
    there: dict[str, str] = {}
    for path in folder.rglob("*"):
        if path.is_file() and ".teamtypev" not in path.parts:
            with contextlib.suppress(FileNotFoundError):  # The daemon may delete it right now.
                there[str(path.relative_to(folder))] = path.read_text()
    return there


def write(path: Path, text: str) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    _ = path.write_text(text)


def scenes(shared: Path, outside: Path) -> dict[str, tuple[Callable[[], object], Callable[[], object]]]:
    """What is there before, and what happens."""
    def nothing() -> None: ...

    def made_and_deleted(wait_s: float) -> Callable[[], None]:
        def act() -> None:
            for number in range(5):
                write(shared / f"short{number}", "short\n")
                time.sleep(wait_s)
                (shared / f"short{number}").unlink()
        return act

    def folder() -> None:
        write(shared / "folder/in/deep", "deep\n")
        write(shared / "folder/top", "top\n")

    return {
        "a file deleted": (lambda: write(shared / "f0", "0\n"), lambda: (shared / "f0").unlink()),
        "a file moved out": (lambda: write(shared / "f1", "1\n"), lambda: os.rename(shared / "f1", outside / "f1")),
        "a file moved in": (lambda: write(outside / "f2", "2\n"), lambda: os.rename(outside / "f2", shared / "f2")),
        "a file moved in over another": (
            lambda: (write(outside / "f3", "new\n"), write(shared / "f3", "old\n")),
            lambda: os.rename(outside / "f3", shared / "f3")),
        "a file moved into a folder made just now": (
            lambda: write(shared / "f4", "4\n"),
            lambda: ((shared / ".trash").mkdir(), os.rename(shared / "f4", shared / ".trash/f4"))),
        "a file moved into a folder": (
            lambda: write(shared / "f5", "5\n"), lambda: os.rename(shared / "f5", shared / ".trash/f5")),
        "a folder made with files": (nothing, folder),
        "a folder renamed": (nothing, lambda: os.rename(shared / "folder", shared / "renamed")),
        "a folder moved out": (nothing, lambda: os.rename(shared / "renamed", outside / "renamed")),
        "a folder moved in": (nothing, lambda: os.rename(outside / "renamed", shared / "back")),
        "a change in that folder": (nothing, lambda: write(shared / "back/in/deep", "deeper\n")),
        "a folder deleted": (nothing, lambda: shutil.rmtree(shared / "back")),
        **{f"files deleted {wait_s} s after they were made": (nothing, made_and_deleted(wait_s))
           for wait_s in (0, 0.05, 0.15, 0.3, 0.6)},
    }


async def play(world: Chaos, person: str) -> list[str]:
    """What went wrong when this person's programs did all of it."""
    await world.setup_folders()
    folders = [world.work / each for each in world.people]
    outside = world.work / "outside"
    outside.mkdir()
    failures: list[str] = []

    async def settled(wanted: dict[str, str]) -> None:
        for _ in range(LIMIT_S * 10):
            if all(files(folder) == wanted for folder in folders):
                break
            await asyncio.sleep(0.1)
        await asyncio.sleep(QUIET_S)

    for name, (prepare, act) in scenes(world.work / person, outside).items():
        _ = prepare()
        await settled(files(world.work / person))
        _ = await asyncio.to_thread(act)
        wanted = files(world.work / person)
        await settled(wanted)
        for folder in folders:
            there = files(folder)
            if there != wanted:
                wrong = sorted(path for path in {*there, *wanted} if there.get(path) != wanted.get(path))
                failures.append(f"{name}, by {person}: {folder.name} is wrong in {wrong}")
    return failures


async def in_a_share(person: str) -> list[str]:
    world = Chaos(Path.cwd() / f"by-{person}", seed=0, n_people=2, settle_limit_s=LIMIT_S)
    world.work.mkdir()
    try:
        return await play(world, person)
    finally:
        await world.close()


async def main() -> None:
    by_sharer, by_joiner = await asyncio.gather(in_a_share("a"), in_a_share("b"))
    if failures := by_sharer + by_joiner:
        raise SystemExit("FAIL:\n" + "\n".join(failures))


if __name__ == "__main__":
    asyncio.run(main())
