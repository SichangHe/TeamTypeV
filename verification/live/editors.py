#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Sichang He
#
# SPDX-License-Identifier: AGPL-3.0-or-later
"""Three people type at once, in Neovim and Emacs, while programs change files and daemons end.

Each line has a unique token. After each scene every file and editor holds every token exactly once
(`Chaos.problems`). Nothing here is random. Run by `whole_product.py`.
"""

import asyncio
import os
import shutil
import signal
import sys
from pathlib import Path
from typing import final

from chaos import CLOSED_FILES, OPEN_FILES, ROOT, Chaos

EMACS = os.environ.get("TEAMTYPEV_EMACS_BINARY") or shutil.which("emacs")
N_LINES = 8
SETTLE_LIMIT_S = 30


@final
class Emacs:
    """An Emacs with the plugin. Its `emacsclient` presses keys as a person would."""

    def __init__(self, world: Chaos, person: str) -> None:
        self.world = world
        self.person = person
        # Emacs wants a folder that only its user can read.
        self.socket = world.work / "emacs" / person

    async def start(self, names: list[str] = OPEN_FILES) -> None:
        assert EMACS
        self.socket.parent.mkdir(mode=0o700)
        with (self.world.work / f"{self.person}.emacs.log").open("ab") as out:
            self.process = await asyncio.create_subprocess_exec(
                EMACS, "--quick", f"--fg-daemon={self.person}",
                "--eval", f'(setq server-socket-dir "{self.socket.parent}")', "--directory", str(ROOT / "emacs-plugin"),
                "--load", "teamtypev", cwd=self.world.work / self.person,
                stdin=asyncio.subprocess.DEVNULL, stdout=out, stderr=out)
        await self.world.until("Emacs to start", self.socket.exists, limit_s=40)
        for name in names:
            await self.open(name)

    async def close(self) -> None:
        self.process.terminate()
        _ = await self.process.wait()

    async def eval(self, form: str) -> str:
        client = shutil.which("emacsclient", path=f"{Path(EMACS or '').parent}:{os.environ['PATH']}")
        assert client
        status, text = await self.world.output(client, "--socket-name", self.socket, "--eval", form)
        if status != 0:
            raise RuntimeError(f"Emacs refused {form}: {text}")
        return text.strip()

    async def in_file(self, name: str, form: str) -> str:
        return await self.eval(f'(progn (switch-to-buffer (get-file-buffer "{self.path(name)}")) {form})')

    def path(self, name: str) -> Path:
        return self.world.work / self.person / name

    async def open(self, name: str) -> None:
        _ = await self.eval(f'(progn (find-file "{self.path(name)}") t)')
        await self.until_shared(name)

    async def until_shared(self, name: str) -> None:
        for _ in range(100):
            if await self.in_file(name, "teamtypev--synced") == "t":
                return
            await asyncio.sleep(0.1)
        raise RuntimeError(f"Emacs does not share {name}")

    async def reopen(self, name: str) -> None:
        # Emacs asks whether to drop a changed buffer; this is the "yes".
        _ = await self.in_file(name, "(progn (set-buffer-modified-p nil) (kill-buffer))")
        await self.open(name)

    async def press(self, name: str, *keys: str) -> None:
        """Each of `keys`, in Emacs Lisp's notation, at once; others' edits may arrive in between."""
        for some in keys:
            _ = await self.in_file(name, f'(progn (execute-kbd-macro "{some}") t)')

    async def type_line(self, name: str) -> None:
        line = self.world.new_marker(self.person, "emacs", name)
        await self.press(name, rf"\M-<\C-sanchor-{self.person}\r\C-a\C-o", line[:-12], line[-12:])
        self.world.present[line] = name

    async def differs(self, name: str) -> bool:
        """Emacs compares, so that nothing has to be unquoted."""
        same = f"""(string= (buffer-string) (with-temp-buffer
            (insert-file-contents "{self.path(name)}") (buffer-string)))"""
        return await self.in_file(name, same) != "t"


async def press_in_nvim(world: Chaos, person: str, name: str, *keys: str) -> None:
    done = await world.lua(person, f'vim.cmd.buffer("{name}") return "ok"')
    assert done is not None and done.strip() == "ok", f"Neovim of {person}: {done}"
    for some in keys:
        status, text = await world.output("nvim", "--server", world.work / f"{person}.nvim", "--remote-send", some)
        assert status == 0, text


async def type_line_in_nvim(world: Chaos, person: str, name: str) -> None:
    line = world.new_marker(person, "nvim", name)
    await press_in_nvim(world, person, name, f"gg/^anchor-{person}$<CR>O", line[:-12], line[-12:], "<Esc>")
    world.present[line] = name


async def settle(world: Chaos, emacs: Emacs | None, scene: str) -> None:
    world.log(f"now settle: {scene}")

    async def problems() -> list[str]:
        found = await world.problems()
        if emacs and not found:
            found = [f"{name} in Emacs differs from the file" for name in OPEN_FILES if await emacs.differs(name)]
        return found

    found = await problems()
    deadline = asyncio.get_running_loop().time() + SETTLE_LIMIT_S
    while found:
        if asyncio.get_running_loop().time() > deadline:
            raise SystemExit(f"FAIL: {scene}:\n" + "\n".join(found[:20]))
        await asyncio.sleep(0.2)
        found = await problems()
    world.log("settled")


async def add_as_agent(world: Chaos, person: str, name: str) -> None:
    n_before = len(world.present)
    await world.edit_as_agent(person, name)
    assert len(world.present) > n_before, f"agent-edit of {person} failed; see events.log"


async def play(world: Chaos) -> None:
    await world.setup_folders()
    emacs = Emacs(world, "b") if EMACS else None
    for person in "ac":
        await world.start_editor(person)
    if emacs:
        await emacs.start()

    async def everybody(who: str) -> None:
        """Each types into a file that all have open, and into another one."""
        async def lines(person: str) -> None:
            for number in range(N_LINES):
                name = OPEN_FILES[number % 4 == 3]
                if person == "b" and emacs:
                    await emacs.type_line(name)
                elif person in world.editors:
                    await type_line_in_nvim(world, person, name)
        _ = await asyncio.gather(*(lines(person) for person in who))

    async def programs(who: str) -> None:
        for person in who:
            for name in CLOSED_FILES + OPEN_FILES:
                await world.edit_from_outside(person, name)
                await add_as_agent(world, person, name)

    async def stop(person: str, how: signal.Signals) -> None:
        world.daemons[person].send_signal(how)
        _ = await asyncio.wait_for(world.daemons[person].wait(), 10)

    async def start(person: str) -> None:
        await world.start_daemon(person)
        await world.until(f"the daemon of {person}", lambda: world.listens(person))

    _ = await asyncio.gather(everybody("abc"), programs("abc"))
    await settle(world, emacs, "everybody typed at once")

    await press_in_nvim(world, "a", OPEN_FILES[0], ":write<CR>")
    if emacs:
        await emacs.press(OPEN_FILES[0], r"\C-x\C-s")
    await everybody("ab")
    await settle(world, emacs, "typing after saving in the editors")

    await stop("c", signal.SIGTERM)
    _ = await asyncio.gather(everybody("abc"), world.edit_from_outside("c", CLOSED_FILES[0]))
    await start("c")
    await settle(world, emacs, "a joiner typed offline")

    await stop("a", signal.SIGKILL)
    _ = await asyncio.gather(everybody("abc"), world.edit_from_outside("a", CLOSED_FILES[1]))
    await start("a")
    await settle(world, emacs, "the sharer's daemon was killed while all typed")

    if emacs:
        await stop("b", signal.SIGKILL)
        for _ in range(100):
            if await emacs.in_file(OPEN_FILES[0], "buffer-read-only") == "t":
                break
            await asyncio.sleep(0.1)
        else:
            raise SystemExit("FAIL: Emacs lets one type although its daemon was killed")
        await everybody("ac")
        await start("b")
        for name in OPEN_FILES:
            await emacs.reopen(name)
        await everybody("abc")
        await settle(world, emacs, "the daemon under Emacs was killed")
        await emacs.close()


async def main() -> None:
    world = Chaos(Path.cwd() / "w", seed=0, n_people=3, settle_limit_s=SETTLE_LIMIT_S)
    world.work.mkdir()
    try:
        await play(world)
    except (AssertionError, RuntimeError) as error:
        raise SystemExit(f"FAIL: {error}") from None
    finally:
        await world.close()


if __name__ == "__main__":
    sys.exit(asyncio.run(main()))
