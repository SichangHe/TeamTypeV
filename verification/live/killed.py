#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 TeamTypeV contributors
#
# SPDX-License-Identifier: AGPL-3.0-or-later
"""Daemons are killed (`kill -9`) at random moments, over and over, while 2 people type and shells
append to the same files. They start again at once or after some seconds. Run by `whole_product.py`;
`--kills 200` for longer.

What must hold in the end
- all files and editors agree, and no line is lost
- `CLOSED_FILES`, where only `Editor` and shells write: each line is there once, and nothing else
- `SAME_FILE`, where both people type at the same place of 1 line, key by key: so is each word, but a
  word of the other one can be inside it. Automerge puts what one person typed there, not knowing
  the next key of the other one, right after the key that it knew
- `OPEN_FILES`, with Neovim: its plugin does not ask yet which edits arrived before a kill, and sends
  those without an answer again, with what the daemon had sent since (docs/robustness.md, step 4).
  Text can be there twice, at most once for each kill
"""

import argparse
import asyncio
import itertools
import json
import os
import random
import re
import signal
import socket
import sys
import time
from collections.abc import Iterable
from pathlib import Path

from chaos import CLOSED_FILES, OPEN_FILES, Chaos
from editors import press_in_nvim

SETTLE_LIMIT_S = 30  # without a change in any file
SAME_FILE = "same.txt"
NAMED_FILES = [*CLOSED_FILES, SAME_FILE]
FILES = OPEN_FILES + NAMED_FILES
PLACES = ["top", "anchor-a", "anchor-b", "here-a", "here-b", "here"]


class Editor:
    """An editor that names its edits, as docs of the editor protocol say, in 1 file. The user types
    only right before the line `here-<person>`, so that it is clear where text goes again. In
    `SAME_FILE` each word begins right before `here`, and goes on where its last key was."""

    def __init__(self, world: Chaos, person: str, name: str) -> None:
        self.world = world
        self.person = person
        self.path = world.work / person / name
        self.name = name
        self.uri = f"file://{self.path}"
        self.buffer = self.path.read_text()
        self.cursor = 0
        self.unanswered: list[tuple[int, str, int, str]] = []
        """Number of the edit, the buffer and the cursor right before it, what was typed."""
        self.unsent: list[str] = []
        """Keys; an empty one begins a word."""
        self.session = ""
        self.has_asked = False
        self.last_n = 0
        self.n_again = 0

    async def run(self) -> None:
        while True:
            try:
                await self.connection()
            except (OSError, asyncio.IncompleteReadError, EOFError):
                await asyncio.sleep(0.02)

    async def ask(self, method: str, params: object) -> dict:
        self.n_asked += 1
        asked = self.n_asked
        self.write(asked, method, params)
        while True:
            answer = await self.read()
            if answer.get("id") == asked:
                if "error" in answer:
                    raise EOFError(answer["error"])
                return answer["result"] if isinstance(answer["result"], dict) else {}

    def write(self, asked: int, method: str, params: object) -> None:
        text = json.dumps({"jsonrpc": "2.0", "id": asked, "method": method, "params": params})
        self.writer.write(text.encode() + b"\n")

    async def read(self) -> dict:
        line = await self.reader.readline()
        if not line.endswith(b"\n"):
            raise EOFError
        return json.loads(line)

    async def connection(self) -> None:
        folder = os.open(self.path.parent / ".teamtypev", os.O_RDONLY)
        try:
            client = socket.socket(socket.AF_UNIX)
            client.connect(f"/proc/self/fd/{folder}/socket")
        finally:
            os.close(folder)
        self.reader, self.writer = await asyncio.open_unix_connection(sock=client, limit=1 << 26)
        try:
            self.n_asked = 0
            can_name = "namedEdits" in await self.ask("daemonWriter", {"namedEdits": True})
            await self.open(can_name)
            await self.share()
        finally:
            self.writer.close()

    async def open(self, can_name: bool) -> None:
        # An older daemon: what had no answer goes again.
        n_answered = n = self.unanswered[0][0] - 1 if self.unanswered else self.last_n
        if self.session and can_name:
            told = (await self.ask("applied", {"uri": self.uri, "session": self.session}))["n"]
            # Forgotten once the file is open again; this editor may have died before it heard that.
            assert told is not None or self.has_asked, f"the daemon of {self.person} forgot a session"
            assert told is None or told >= n_answered, f"the daemon of {self.person} forgot an answered edit"
            n = n_answered if told is None else told
            self.has_asked = True
        self.last_n = max(self.last_n, n)
        self.unanswered = [edit for edit in self.unanswered if edit[0] > n]
        text, cursor = self.unanswered[0][1:3] if self.unanswered else (self.buffer, self.cursor)
        again = [typed for *_, typed in self.unanswered]
        self.n_again += len(again)
        session = f"{random.randrange(1 << 64):x}" if can_name else ""
        await self.ask("open", {"uri": self.uri, "content": text, "daemonWrites": True,
                                **({"session": session} if can_name else {})})
        self.buffer, self.cursor = text, cursor
        self.session = session
        self.has_asked = False
        self.unanswered = []
        self.last_n = self.n_sent = self.n_received = 0
        self.unsent = again + self.unsent

    def send(self) -> None:
        if self.name != SAME_FILE:
            self.cursor = self.buffer.index(f"here-{self.person}\n")
        elif not self.unsent[0]:
            self.cursor = self.buffer.index("here\n")
        keys = itertools.takewhile(bool, self.unsent[1:]) if self.name == SAME_FILE else self.unsent[1:]
        keys = [self.unsent[0], *keys]
        self.unsent = self.unsent[len(keys):]
        typed = "".join(keys)
        if not typed:
            return
        at = self.cursor
        line = self.buffer.count("\n", 0, at)
        character = at - (self.buffer.rfind("\n", 0, at) + 1)
        place = {"line": line, "character": character}
        self.last_n += 1
        self.unanswered.append((self.last_n, self.buffer, at, typed))
        self.buffer = self.buffer[:at] + typed + self.buffer[at:]
        self.cursor += len(typed)
        name = {"session": self.session, "n": self.last_n} if self.session else {}
        self.n_asked += 1
        self.write(self.n_asked, "edit", {
            "uri": self.uri, "revision": self.n_received, **name,
            "delta": [{"range": {"start": place, "end": place}, "replacement": typed}]})
        self.n_sent += 1

    async def share(self) -> None:
        read = asyncio.create_task(self.read())
        try:
            while True:
                if self.unsent:
                    self.send()
                done, _ = await asyncio.wait([read], timeout=0.005)
                if done:
                    self.take(read.result())
                    read = asyncio.create_task(self.read())
        finally:
            read.cancel()

    def take(self, message: dict) -> None:
        if message.get("method") == "edit":
            params = message["params"]
            # Otherwise the daemon sends it again, changed to fit what was typed here.
            if params["revision"] == self.n_sent:
                self.apply(params["delta"])
                self.n_received += 1
        elif "id" in message:
            assert "error" not in message, message
            _ = self.unanswered.pop(0)

    def apply(self, delta: list[dict]) -> None:
        starts = [0, *(at + 1 for at, char in enumerate(self.buffer) if char == "\n")]
        offset = lambda place: starts[place["line"]] + place["character"]
        ops = sorted((offset(op["range"]["start"]), offset(op["range"]["end"]), op["replacement"]) for op in delta)
        for start, end, text in reversed(ops):
            self.buffer = self.buffer[:start] + text + self.buffer[end:]
            # What comes right at the cursor goes after it: the word stays whole.
            if start < self.cursor:
                self.cursor = start + len(text) + max(self.cursor - end, 0)


async def type_in_nvim(world: Chaos, person: str, rng: random.Random) -> None:
    """Key by key at times, so that a kill comes in the middle of a line, too."""
    name = rng.choice(OPEN_FILES)
    line = world.new_marker(person, "nvim", name)
    n_keys = rng.choice([3, 8, 100])
    # `nvim` takes what starts with a `-` for an option.
    keys = re.findall(f".{{{n_keys}}}-*|.+", line)
    await press_in_nvim(world, person, name, f"gg/^anchor-{person}$<CR>O", *keys, "<Esc>")
    world.present[line] = name


async def append(world: Chaos, person: str, rng: random.Random) -> None:
    """Not a program that reads a file and writes it whole: that can take others' new lines away."""
    await world.edit_from_outside(person, rng.choice(FILES))


def is_garbled(line: str, text: str) -> bool:
    """Whether `text` has `line` with other text in between, at most over 2 lines."""
    def has(found: Iterable[str]) -> bool:
        rest = iter(found)
        return all(char in rest for char in line)
    return any(map(has, map("".join, itertools.pairwise(text.split("\n")))))


async def problems(world: Chaos, editors: list[Editor]) -> tuple[list[str], int]:
    """And how much is twice where Neovim types."""
    found = [f"the daemon of {person} ended; see its log" for person, daemon in world.daemons.items()
             if daemon.returncode is not None or "panicked" in (world.work / f"{person}.log").read_text()]
    n_twice = 0
    for name in FILES:
        text = world.text("a", name)
        found += [f"{name} of a and b differ"] if world.text("b", name) != text else []
        found += [f"{name} differs in the editor of {editor.person}" for editor in editors
                  if editor.name == name and (editor.buffer != text or editor.unanswered or editor.unsent)]
        rest = text
        if name == SAME_FILE:
            ends = {"named": " ", "echo": "\n"}
            typed = "here\n" + "".join(line + ends[line.split("-")[1]] for line, of in world.present.items() if of == name)
            difference = {char: count for char in set(typed + text)
                          if (count := text.count(char) - typed.count(char))}
            found += [f"{name}: too many or too few of {difference}"] if difference else []
        for line, of in world.present.items():
            is_lost = of == name and line not in rest
            if is_lost and (name in CLOSED_FILES or not is_garbled(line, text)):
                found.append(f"{name}: lost {line}")
            rest = rest.replace(line, "", 1)
        odd = [word for word in rest.split() if word not in PLACES]
        found += [f"{name}: twice, or nobody wrote it: {line}" for line in odd if name in CLOSED_FILES]
        n_twice += len(odd) if name in OPEN_FILES else 0
    if found:
        return found, n_twice
    for person, name in itertools.product(world.editors, OPEN_FILES):
        buffer = await world.lua(person, f'return table.concat(vim.api.nvim_buf_get_lines('
                                         f'vim.fn.bufnr("{name}"), 0, -1, true), "\\n")')
        if buffer is None or buffer.rstrip("\n") != world.text(person, name).rstrip("\n"):
            found.append(f"{name} differs in the Neovim of {person}")
    return found, n_twice


async def play(world: Chaos, rng: random.Random, n_kills: int) -> str:
    await world.setup_folders()
    _ = (world.work / "a" / SAME_FILE).write_text("here\n")
    for name in OPEN_FILES + CLOSED_FILES:
        with (world.work / "a" / name).open("a") as out:
            _ = out.write("here-a\nhere-b\n")
    await world.until("the places to type", lambda: all(
        world.text("b", name).endswith("here-b\n") for name in OPEN_FILES + CLOSED_FILES))
    await world.until("the same place to type", lambda: world.text("b", SAME_FILE) == "here\n")
    for person in world.people:
        await world.start_editor(person)
    editors = [Editor(world, person, name) for person in world.people for name in NAMED_FILES]
    running = [asyncio.create_task(editor.run()) for editor in editors]
    is_over = asyncio.Event()

    async def type_named(_: Chaos, person: str, rng: random.Random) -> None:
        editor = rng.choice([editor for editor in editors if editor.person == person])
        line = world.new_marker(person, "named", editor.name)
        n_keys = rng.choice([1, 3, 100])
        world.present[line] = editor.name
        editor.unsent.append("")
        end = " " if editor.name == SAME_FILE else "\n"
        for at in range(0, len(line) + 1, n_keys):
            editor.unsent.append(f"{line}{end}"[at:at + n_keys])
            await asyncio.sleep(rng.choice([0, 0.002, 0.02]))

    async def keep(act, person: str, pause_s: float) -> None:
        while not is_over.is_set():
            await act(world, person, rng)
            await asyncio.sleep(rng.uniform(0, pause_s))

    kinds = [(type_in_nvim, 0.05), (type_named, 0.1), (append, 0.2)]
    busy = [asyncio.create_task(keep(act, person, pause_s)) for person in world.people for act, pause_s in kinds]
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
        for task in running + busy:
            if task.done():
                await task
    await asyncio.sleep(0.5)
    is_over.set()
    _ = await asyncio.gather(*busy)

    began = moved = time.monotonic()
    texts: list[str] = []
    while True:
        now = [world.text(person, name) for person in world.people for name in FILES]
        if now != texts:
            texts, moved = now, time.monotonic()
        found, n_twice = await problems(world, editors)
        if not found and n_twice <= n_kills:
            break
        world.log(f"not yet: {len(found)} problems, {found[:3]}")
        # On a busy computer Neovim can take minutes to catch up. That is late, not lost: only wait for rest.
        if time.monotonic() - moved > SETTLE_LIMIT_S:
            raise AssertionError(f"of {len(world.present)} lines, {len(found)} problems, {n_twice} twice with Neovim "
                                 f"after {n_kills} kills:\n" + "\n".join(found[:20]))
        await asyncio.sleep(0.5)
    for task in running:
        _ = task.cancel()
    return (f"{len(world.present)} lines, {n_kills} kills, {sum(editor.n_again for editor in editors)} named edits "
            f"sent again, {n_twice} twice with Neovim, all agree after {time.monotonic() - began:.1f} s")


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
