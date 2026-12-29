#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Sichang He
#
# SPDX-License-Identifier: AGPL-3.0-or-later
"""Interrupt daemons at random while several people edit, and look for lost or doubled text.

Each person has a real daemon and a headless Neovim with the plugin. In every round all of them
add and delete unique lines through Neovim, `agent-edit`, and `echo >>` from outside, while some
daemons are stopped, killed or frozen and come back. After the round everything must agree: the
files of all people, the Neovim buffers, and every line that was accepted, exactly once.
See `chaos.md`.
"""

import argparse
import asyncio
import os
import random
import re
import shutil
import signal
import socket
import sys
import time
from collections import Counter
from pathlib import Path
from typing import final

ROOT = Path(__file__).resolve().parents[2]
BINARY = Path(os.environ.get("TEAMTYPEV_BINARY", ROOT / "target/debug/teamtypev"))
PLUGIN = Path(os.environ.get("TEAMTYPEV_NVIM_PLUGIN", ROOT / "nvim-plugin"))
OPEN_FILES = ["open0.txt", "open1.txt"]
CLOSED_FILES = ["closed0.txt", "closed1.txt"]
COPIES_AFTER_S = 20
"""Edits held back while offline are sent again within 15 s after the daemon is back."""
MARKER = re.compile(r"^[a-h]-(?:nvim|emacs|agent|echo)-\d+-[a-z]{24}$")

# Recovery buffers have no name. Only the plugin's warning identifies their source.
TRACK_COPIES = """lua
    local notify = vim.notify
    vim.notify = function(msg, ...)
        local uri, copy = msg:match("^TeamTypeV lost the reply for (.+)%. Compare your copy with :buffer (%d+)$")
        if copy then vim.b[tonumber(copy)].chaos_source = vim.uri_to_fname(uri) end
        return notify(msg, ...)
    end""".replace("\n", " ")


@final
class Chaos:
    def __init__(self, work: Path, seed: int, n_people: int, settle_limit_s: float) -> None:
        self.work = work
        self.rng = random.Random(seed)
        self.people = "abcdefgh"[:n_people]
        self.settle_limit_s = settle_limit_s
        self.daemons: dict[str, asyncio.subprocess.Process] = {}
        self.editors: dict[str, asyncio.subprocess.Process] = {}
        self.n_markers = 0
        self.targets: dict[str, str] = {}
        self.present: dict[str, str] = {}
        """Marker of a line that must exist, to its file."""
        self.deleted: set[str] = set()
        self.last_buffer_before_delete: dict[str, int] = {}
        self.confirmed_deleted: set[str] = set()
        self.confirmed_present: set[str] = set()
        self.refused: set[str] = set()
        self.uncertain: set[str] = set()
        """Markers whose delivery is unknown: they may exist, once."""
        self.uncertain_deletions: set[str] = set()
        self.in_copies: set[str] = set()
        """Markers whose delivery Neovim could not confirm: it kept a copy and told the user."""
        self.quit_offline: set[str] = set()
        """Markers whose Neovim quit while its daemon was away, before anybody had the edit."""
        self.faults: Counter[str] = Counter()

    def log(self, text: str) -> None:
        with (self.work / "events.log").open("a") as out:
            _ = out.write(f"{time.monotonic():.2f} {text}\n")

    async def output(self, *command: str | Path, timeout_s: float = 20) -> tuple[int, str]:
        process = await asyncio.create_subprocess_exec(
            *map(str, command), stdout=asyncio.subprocess.PIPE, stderr=asyncio.subprocess.STDOUT)
        try:
            text, _ = await asyncio.wait_for(process.communicate(), timeout_s)
        except TimeoutError:
            process.kill()
            _ = await process.wait()
            return -1, "timeout"
        return process.returncode or 0, text.decode(errors="replace")

    async def until(self, what: str, probe, limit_s: float = 60) -> None:
        deadline = time.monotonic() + limit_s
        while not probe():
            if time.monotonic() > deadline:
                raise RuntimeError(f"timed out waiting for {what}")
            await asyncio.sleep(0.1)

    async def start_daemon(self, person: str) -> None:
        command = ["share", "--no-join-code", "--show-secret-address"] if person == "a" else ["join"]
        with (self.work / f"{person}.log").open("ab") as out:
            self.daemons[person] = await asyncio.create_subprocess_exec(
                str(BINARY), *command, cwd=self.work / person, stdin=asyncio.subprocess.DEVNULL,
                stdout=out, stderr=out)

    async def start_editor(self, person: str) -> None:
        listening = self.work / f"{person}.nvim"
        listening.unlink(missing_ok=True)
        with (self.work / f"{person}.nvim.log").open("ab") as out:
            self.editors[person] = await asyncio.create_subprocess_exec(
                "nvim", "--headless", "--clean", "-n", "--listen", str(listening), "--cmd",
                f"set runtimepath^={PLUGIN}", "--cmd", TRACK_COPIES, "-p", *OPEN_FILES, cwd=self.work / person,
                stdin=asyncio.subprocess.DEVNULL, stdout=out, stderr=out,
                env=dict(os.environ, TEAMTYPEV_BINARY=str(BINARY),
                         PATH=f"{BINARY.parent}:{os.environ['PATH']}"))
        await self.until(f"Neovim of {person}", listening.exists)

    async def lua(self, person: str, body: str) -> str | None:
        """Runs a Lua function body in a person's Neovim."""
        quoted = body.replace("'", "''")
        status, text = await self.output(
            "nvim", "--server", self.work / f"{person}.nvim", "--remote-expr",
            f"luaeval('(function() {quoted} end)()')")
        return text if status == 0 else None

    async def setup_folders(self) -> None:
        """All folders are shared and have the same files."""
        for person in self.people:
            (self.work / person / ".teamtypev").mkdir(parents=True)
        anchors = "".join(f"anchor-{person}\n" for person in self.people)
        for name in OPEN_FILES + CLOSED_FILES:
            _ = (self.work / "a" / name).write_text(f"top\n{anchors}")
        await self.start_daemon("a")
        log = self.work / "a.log"
        await self.until("the address", lambda: re.search(r"peer=[^\s\x1b]+", log.read_text()))
        address = re.search(r"peer=[^\s\x1b]+", log.read_text())
        assert address
        for person in self.people[1:]:
            _ = (self.work / person / ".teamtypev/config").write_text(address.group() + "\n")
            await self.start_daemon(person)
        await self.until("the first sync", lambda: all(
            (self.work / person / name).exists() and self.text(person, name) == f"top\n{anchors}"
            for person in self.people for name in OPEN_FILES + CLOSED_FILES))

    async def setup(self) -> None:
        await self.setup_folders()
        for person in self.people:
            await self.start_editor(person)
        await asyncio.sleep(2)

    def text(self, person: str, name: str) -> str:
        try:
            return (self.work / person / name).read_text()
        except FileNotFoundError:
            return "(missing)"

    def new_marker(self, person: str, kind: str, name: str) -> str:
        self.n_markers += 1
        # Different lines of real text have little in common, so neither do these.
        letters = random.Random(self.n_markers).choices("abcdefghijklmnopqrstuvwxyz", k=24)
        marker = f"{person}-{kind}-{self.n_markers}-{''.join(letters)}"
        self.targets[marker] = name
        return marker

    async def edit_in_nvim(self, person: str) -> None:
        name = self.rng.choice(OPEN_FILES)
        mine = [m for m, file in self.present.items() if file == name and m.startswith(person)]
        if mine and self.rng.random() < 0.3:
            marker = self.rng.choice(mine)
            done = await self.lua(person, f'''
                local b = vim.fn.bufnr("{name}")
                if not vim.bo[b].modifiable then return "refused" end
                for i, line in ipairs(vim.api.nvim_buf_get_lines(b, 0, -1, true)) do
                    if line == "{marker}" then
                        vim.api.nvim_buf_set_lines(b, i - 1, i, true, {{}})
                        return "done:" .. vim.fn.bufnr("$")
                    end
                end
                return "absent"'''.replace("\n", " "))
            if done and done.startswith("done:") and marker in self.present:
                self.last_buffer_before_delete[marker] = int(done.removeprefix("done:"))
                del self.present[marker]
                self.deleted.add(marker)
            elif done is None and marker in self.present:
                del self.present[marker]
                self.uncertain.add(marker)
                self.uncertain_deletions.add(marker)
            self.log(f"{person} deletes {marker} from {name}: {done}")
            return
        marker = self.new_marker(person, "nvim", name)
        self.uncertain.add(marker)
        done = await self.lua(person, f'''
            local b = vim.fn.bufnr("{name}")
            if not vim.bo[b].modifiable then return "refused" end
            local row = 1 + {self.rng.randrange(10**6)} % vim.api.nvim_buf_line_count(b)
            vim.api.nvim_buf_set_lines(b, row, row, true, {{"{marker}"}})
            return "done"'''.replace("\n", " "))
        if done == "done":
            self.uncertain.discard(marker)
            self.present[marker] = name
        elif done == "refused":
            self.uncertain.discard(marker)
            self.refused.add(marker)
        self.log(f"{person} types {marker} into {name}: {done}")

    async def edit_as_agent(self, person: str, name: str) -> None:
        marker = self.new_marker(person, "agent", name)
        self.uncertain.add(marker)
        status, text = await self.output(
            BINARY, "agent-edit", "--directory", self.work / person, "--file", name,
            "--old", f"anchor-{person}\n", "--new", f"{marker}\nanchor-{person}\n")
        if status != 0 and "Agent edit needs a running daemon" in text:
            self.uncertain.discard(marker)
            self.refused.add(marker)
        elif status == 0 or any(marker in self.text(p, name).splitlines() for p in self.people):
            self.uncertain.discard(marker)
            self.present[marker] = name
        self.log(f"{person} agent-edit {marker} in {name}: {status} {text.strip()[-200:]}")

    async def edit_from_outside(self, person: str, name: str) -> None:
        marker = self.new_marker(person, "echo", name)
        with (self.work / person / name).open("a") as out:
            _ = out.write(f"{marker}\n")
        self.present[marker] = name
        self.log(f"{person} echo {marker} >> {name}")

    async def edit(self, person: str, stop: asyncio.Event) -> None:
        while not stop.is_set():
            action = self.rng.choice(["nvim", "nvim", "nvim", "agent", "outside"])
            if action == "nvim":
                await self.edit_in_nvim(person)
            elif action == "agent":
                await self.edit_as_agent(person, self.rng.choice(OPEN_FILES + CLOSED_FILES))
            else:
                await self.edit_from_outside(person, self.rng.choice(CLOSED_FILES))
            await asyncio.sleep(self.rng.uniform(0, 0.3))

    async def interrupt(self, person: str) -> None:
        how = self.rng.choice(["stop", "kill", "kill", "freeze"])
        self.faults[how] += 1
        away_s = self.rng.choice([0, 0.5, 3, 8])
        self.log(f"{how} the daemon of {person} for {away_s} s")
        daemon = self.daemons[person]
        if how == "freeze":
            daemon.send_signal(signal.SIGSTOP)
            await asyncio.sleep(away_s)
            daemon.send_signal(signal.SIGCONT)
            return
        daemon.send_signal(signal.SIGTERM if how == "stop" else signal.SIGKILL)
        _ = await asyncio.wait_for(daemon.wait(), 20)
        restart_editor = self.rng.random() < 0.3
        if restart_editor:
            # Its text is in the daemon's hands only if it was saved: as when a person quits.
            await self.settle_editor_gone(person)
        await asyncio.sleep(away_s)
        await self.start_daemon(person)
        if restart_editor:
            await self.until(f"the daemon of {person}", lambda: self.listens(person))
            await self.start_editor(person)

    def listens(self, person: str) -> bool:
        """A killed daemon leaves its socket file behind, so existing is not enough."""
        # Relative to the open folder: a socket's path is limited to about 100 bytes.
        folder = os.open(self.work / person / ".teamtypev", os.O_RDONLY)
        try:
            with socket.socket(socket.AF_UNIX) as client:
                client.connect(f"/proc/self/fd/{folder}/socket")
            return True
        except OSError:
            return False
        finally:
            os.close(folder)

    async def settle_editor_gone(self, person: str) -> None:
        """The editor quits while disconnected: lines only its buffer has are no longer owed."""
        editor = self.editors[person]
        editor.kill()
        _ = await editor.wait()
        for marker, name in list(self.present.items()):
            if marker not in self.confirmed_present and marker.startswith(f"{person}-nvim-") and not any(
                    marker in self.text(p, name) for p in self.people):
                del self.present[marker]
                self.uncertain.add(marker)
                self.quit_offline.add(marker)
        for marker in self.deleted - self.confirmed_deleted:
            if marker.startswith(f"{person}-"):
                self.deleted.discard(marker)
                self.uncertain.add(marker)
                self.uncertain_deletions.add(marker)
                self.quit_offline.add(marker)

    async def set_aside_copied(self, name: str, lost: set[str], back: set[str]) -> None:
        """Lines whose fate the person was told to check: a copy of the buffer has them (typed) or
        lacks them (deleted), while the shared file does not agree."""
        for person in self.people:
            # People delete in Neovim also lines that they added with `agent-edit`.
            mine = {m for m in lost if m.startswith(f"{person}-nvim-")}
            mine |= {m for m in back if m.startswith(f"{person}-")}
            copies = mine and await self.lua(person, f'''
                local copies = {{}}
                for _, b in ipairs(vim.api.nvim_list_bufs()) do
                    if vim.b[b].chaos_source == vim.fn.fnamemodify("{name}", ":p") and vim.bo[b].modified then
                        table.insert(copies, b .. ":" ..
                            table.concat(vim.api.nvim_buf_get_lines(b, 0, -1, true), "\\n"))
                    end
                end
                return table.concat(copies, "\\1")'''.replace("\n                ", " "))
            texts = [text.split(":", 1) for text in (copies or "").split("\1") if text]
            for marker in mine:
                if any(int(buf) > self.last_buffer_before_delete.get(marker, 0)
                       and (marker in text.splitlines()) == (marker in lost) for buf, text in texts):
                    _ = self.present.pop(marker, None)
                    self.deleted.discard(marker)
                    self.uncertain.add(marker)
                    if marker in back:
                        self.uncertain_deletions.add(marker)
                    self.in_copies.add(marker)
                    self.log(f"{marker} of {name} is in a copy in the Neovim of {person}")

    async def problems(self, last_try: bool) -> list[str]:
        found: list[str] = []
        for person, daemon in self.daemons.items():
            if daemon.returncode is not None:
                found.append(f"the daemon of {person} ended with {daemon.returncode}")
            if "panicked" in (self.work / f"{person}.log").read_text(errors="replace"):
                found.append(f"the daemon of {person} panicked")
        for name in OPEN_FILES + CLOSED_FILES:
            reference = self.text("a", name)
            for person in self.people[1:]:
                if self.text(person, name) != reference:
                    found.append(f"{name} of {person} differs from {name} of a")
            lines = Counter(line for line in reference.splitlines() if MARKER.match(line))
            found += [f"{name}: unexpected {m}" for m in lines if self.targets.get(m) != name]
            owed = {marker for marker, file in self.present.items() if file == name}
            if last_try:
                await self.set_aside_copied(name, owed - self.confirmed_present - set(lines),
                                            (self.deleted - self.confirmed_deleted) & set(lines))
                owed &= self.present.keys()
            found += [f"{name}: lost {marker}" for marker in owed - set(lines)]
            found += [f"{name}: {n} times {marker}" for marker, n in lines.items() if n > 1]
            found += [f"{name}: deleted {marker} is back" for marker in self.deleted & set(lines)]
            found += [f"{name}: refused {marker} appeared" for marker in self.refused & set(lines)]
            odd = [line for line in reference.splitlines() if not MARKER.match(line)]
            if sorted(odd) != sorted(["top", *(f"anchor-{p}" for p in self.people)]):
                found.append(f"{name}: other lines are {odd}")
        if found:
            return found
        buffers = await asyncio.gather(*(self.lua(person, f'''
            return table.concat(vim.api.nvim_buf_get_lines(vim.fn.bufnr("{name}"), 0, -1, true),
            "\\n")'''.replace("\n            ", " ")) for person in self.editors for name in OPEN_FILES))
        where = [(person, name) for person in self.editors for name in OPEN_FILES]
        return [f"{name} in the Neovim of {person} differs from the file"
                for (person, name), buffer in zip(where, buffers)
                if buffer is None or buffer.rstrip("\n") != self.text(person, name).rstrip("\n")]

    def confirm_round(self) -> None:
        """Agreement proves delivery even when the command timed out or Neovim quit."""
        for name in OPEN_FILES + CLOSED_FILES:
            for marker in self.uncertain.intersection(self.text("a", name).splitlines()):
                self.present[marker] = name
                self.uncertain.remove(marker)
                self.quit_offline.discard(marker)
                self.in_copies.discard(marker)
        self.deleted.update(self.uncertain_deletions & self.uncertain)
        self.uncertain -= self.uncertain_deletions
        self.quit_offline -= self.uncertain_deletions
        self.in_copies -= self.uncertain_deletions
        self.uncertain_deletions.clear()
        self.confirmed_present = set(self.present)
        self.confirmed_deleted = self.deleted.copy()

    async def round(self, n_faults: int) -> tuple[list[str], float]:
        stop = asyncio.Event()
        editors = [asyncio.create_task(self.edit(person, stop)) for person in self.people]
        await asyncio.sleep(1)
        victims = self.rng.sample(self.people, min(n_faults, len(self.people)))

        async def later(person: str) -> None:
            await asyncio.sleep(self.rng.uniform(0, 3))
            await self.interrupt(person)

        _ = await asyncio.gather(*(later(person) for person in victims))
        await asyncio.sleep(1)
        stop.set()
        _ = await asyncio.gather(*editors)
        began = time.monotonic()
        tried_copies = False
        while found := await self.problems(last_try=tried_copies):
            waited_s = time.monotonic() - began
            if waited_s > self.settle_limit_s:
                break
            tried_copies = waited_s > COPIES_AFTER_S
            await asyncio.sleep(0.5)
        if not found:
            self.confirm_round()
        return found, time.monotonic() - began

    async def close(self) -> None:
        for process in [*self.editors.values(), *self.daemons.values()]:
            if process.returncode is None:
                process.kill()
                _ = await process.wait()


async def run(args: argparse.Namespace) -> bool:
    work: Path = args.work.resolve()
    work.mkdir(parents=True)
    chaos = Chaos(work, args.seed, args.people, args.settle_limit_s)
    slowest_s = 0.0
    try:
        await chaos.setup()
        for number in range(args.rounds):
            chaos.log(f"round {number}")
            found, settle_s = await chaos.round(chaos.rng.randint(1, 3))
            slowest_s = max(slowest_s, settle_s)
            chaos.log(f"settled after {settle_s:.1f} s: {found or 'fine'}")
            if found:
                print(f"seed {args.seed}, round {number}, after {settle_s:.0f} s; kept {work}")
                print("\n".join(found[:20]))
                return False
    finally:
        await chaos.close()
    print(f"seed {args.seed}: fine; {args.rounds} rounds, interruptions {dict(chaos.faults)}, "
          f"{chaos.n_markers} attempts, {len(chaos.refused)} refused insertions, not judged: "
          f"{len(chaos.uncertain - chaos.in_copies - chaos.quit_offline)} unconfirmed, "
          f"{len(chaos.quit_offline)} where Neovim quit offline, "
          f"{len(chaos.in_copies)} in copies Neovim kept; "
          f"slowest agreement {slowest_s:.1f} s")
    shutil.rmtree(work)
    return True


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    _ = parser.add_argument("--work", type=Path, required=True, help="a folder that does not exist yet")
    _ = parser.add_argument("--seed", type=int, default=1)
    _ = parser.add_argument("--rounds", type=int, default=5)
    _ = parser.add_argument("--people", type=int, default=4, choices=range(3, 9))
    _ = parser.add_argument("--settle-limit-s", type=float, default=60)
    sys.exit(0 if asyncio.run(run(parser.parse_args())) else 1)
