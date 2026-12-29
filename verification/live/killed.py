#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 TeamTypeV contributors
#
# SPDX-License-Identifier: AGPL-3.0-or-later
"""Daemons are killed (`kill -9`) at random moments, over and over, while 2 people type in Neovim
and shells append to the same files. They start again at once or after some seconds. In the end
every file and buffer has every line once. Run by `whole_product.py`; `--kills 200` for longer.
"""

import argparse
import asyncio
import random
import signal
import sys
import time
from collections import Counter
from pathlib import Path

from chaos import CLOSED_FILES, OPEN_FILES, Chaos
from editors import press_in_nvim

SETTLE_LIMIT_S = 60


async def type_line(world: Chaos, person: str, rng: random.Random) -> None:
    """Key by key at times, so that a kill comes in the middle of a line, too."""
    name = rng.choice(OPEN_FILES)
    line = world.new_marker(person, "nvim", name)
    n_keys = rng.choice([3, 8, 100])
    keys = [line[at:at + n_keys] for at in range(0, len(line), n_keys)]
    await press_in_nvim(world, person, name, f"gg/^anchor-{person}$<CR>O", *keys, "<Esc>")
    world.present[line] = name


async def append(world: Chaos, person: str, rng: random.Random) -> None:
    """Not a program that reads a file and writes it whole: that can take others' new lines away."""
    await world.edit_from_outside(person, rng.choice(OPEN_FILES + CLOSED_FILES))


async def play(world: Chaos, rng: random.Random, n_kills: int) -> str:
    await world.setup_folders()
    for person in world.people:
        await world.start_editor(person)
    is_over = asyncio.Event()

    async def keep(act, person: str, pause_s: float) -> None:
        while not is_over.is_set():
            await act(world, person, rng)
            await asyncio.sleep(rng.uniform(0, pause_s))

    busy = [asyncio.create_task(keep(act, person, pause_s))
            for person in world.people for act, pause_s in [(type_line, 0.05), (append, 0.2)]]
    for number in range(n_kills):
        # Often right after a start, while the daemon recovers.
        await asyncio.sleep(rng.choice([0.05, 0.3, 1]) * rng.random())
        person = rng.choice("aaab")
        daemon = world.daemons[person]
        assert daemon.returncode is None, f"the daemon of {person} ended before kill {number}; see {person}.log"
        daemon.send_signal(signal.SIGKILL)
        _ = await asyncio.wait_for(daemon.wait(), 10)
        away_s = rng.choice([0, 0, 0, 0.5, 3])
        world.log(f"killed the daemon of {person} for {away_s} s")
        await asyncio.sleep(away_s)
        await world.start_daemon(person)
    await asyncio.sleep(0.5)
    is_over.set()
    _ = await asyncio.gather(*busy)

    began = time.monotonic()
    while found := await world.problems():
        if time.monotonic() - began > SETTLE_LIMIT_S:
            kinds = Counter(" ".join(word for word in problem.split() if "-" not in word) for problem in found)
            raise AssertionError(f"{len(world.present)} lines, {dict(kinds)}:\n" + "\n".join(found[:20]))
        await asyncio.sleep(0.5)
    return f"{len(world.present)} lines, {n_kills} kills, all agree after {time.monotonic() - began:.1f} s"


async def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    _ = parser.add_argument("--kills", type=int, default=25)
    _ = parser.add_argument("--seed", type=int, default=random.randrange(10**6), help="fixes choices, not timing")
    args = parser.parse_args()
    world = Chaos(Path.cwd() / "w", seed=args.seed, n_people=2, settle_limit_s=SETTLE_LIMIT_S)
    world.work.mkdir()
    try:
        print(f"seed {args.seed}:", await play(world, random.Random(args.seed), args.kills))
    except (AssertionError, RuntimeError) as error:
        raise SystemExit(f"FAIL: seed {args.seed}: {error}") from None
    finally:
        await world.close()


if __name__ == "__main__":
    sys.exit(asyncio.run(main()))
