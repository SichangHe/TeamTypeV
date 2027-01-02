#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 TeamTypeV contributors
#
# SPDX-License-Identifier: AGPL-3.0-or-later
"""Rehearse the update from a published build to a new one, with the real programs and editors.

Nobody may lose or double text, and who does it wrong must be told plainly. Prints only failures.

Each part runs in a systemd scope of its own (100 tasks, 1500 MB, 80 s), 3 at a time, so about 4 CPU
cores and 2 GB of memory for some minutes, and a few MB written. Each has its own relay
(`local_network.py`, needs `uvx`), daemons and headless editors. Linux with a user systemd only.
"""

import argparse
import hashlib
import os
import re
import shutil
import signal
import subprocess
import sys
import tempfile
import threading
import time
import traceback
from collections import Counter
from collections.abc import Callable
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

LIVE = Path(__file__).resolve().parent
REPO = LIVE.parent.parent
PART_LIMIT_S = 80
FILES = {"a.txt": "top a\n", "b.txt": "top b\n", "del.txt": "to delete\n", "ren.txt": "to rename\n",
         "sub/c.txt": "top c\n"}
WARNING_SIGNS = re.compile(r"(?i)teamtypev|update|lost|stopped|did not|not shared")

FAILURES: list[str] = []
PROCESSES: list[subprocess.Popen[bytes]] = []


def check(condition: object, told: str) -> None:
    if not condition:
        FAILURES.append(told)


def until(what: str, probe: Callable[[], object], limit_s: float = 15) -> None:
    end_s = time.monotonic() + limit_s
    while not probe():
        if time.monotonic() > end_s:
            raise AssertionError(f"no {what} after {limit_s} s")
        time.sleep(0.05)


def start(command: list[str | Path], log: Path, cwd: Path, env: dict[str, str]) -> subprocess.Popen[bytes]:
    with log.open("ab") as out:
        process = subprocess.Popen(command, cwd=cwd, env=env, stdin=subprocess.DEVNULL, stdout=out,
                                   stderr=out, start_new_session=True)
    PROCESSES.append(process)
    return process


def end(process: subprocess.Popen[bytes], how: int = signal.SIGKILL) -> None:
    if process.poll() is None:
        os.killpg(process.pid, how)
        try:
            _ = process.wait(15)
        except subprocess.TimeoutExpired:
            check(False, f"{process.args} did not end after signal {how}")
            os.killpg(process.pid, signal.SIGKILL)


class Part:
    """The folders, programs and network of 1 part."""

    def __init__(self, args: argparse.Namespace, work: Path) -> None:
        self.args = args
        self.work = work
        home = work / "home"
        home.mkdir()
        _ = (home / ".gitconfig").write_text("[user]\nname = Ada\nemail = ada@example.org\n")
        self.env = dict(os.environ, HOME=str(home), TOKIO_WORKER_THREADS="2", RAYON_NUM_THREADS="1")
        self.options: list[str] = []

    def network(self) -> None:
        options = self.work / "network"
        _ = start(["python3", LIVE / "local_network.py", "--relay", self.args.relay, options],
                  self.work / "network.log", self.work, dict(os.environ, TOKIO_WORKER_THREADS="2"))
        until("local network", options.exists, 40)
        self.options = options.read_text().split()


class Person:
    def __init__(self, part: Part, name: str) -> None:
        self.part, self.name = part, name
        self.folder = part.work / name
        (self.folder / ".teamtypev").mkdir(parents=True, mode=0o700)
        self.bin = part.work / f"{name}.bin"
        self.bin.mkdir()
        self.log = part.work / f"{name}.log"
        self.env = dict(part.env, PATH=f"{self.bin}:{part.env['PATH']}")
        self.daemon: subprocess.Popen[bytes] | None = None
        self.program = ""
        self.install("old")

    def install(self, program: str) -> None:
        """What the installer does: another program under the same name."""
        self.program = program
        link = self.bin / "teamtypev"
        link.unlink(missing_ok=True)
        link.symlink_to(self.part.args.old_program if program == "old" else self.part.args.new_program)

    def command(self) -> list[str]:
        options = self.part.options
        if self.name == "sharer":
            return ["share", "--no-join-code", "--show-secret-address", *_only(options, "share")]
        return ["join", *_only(options, "join")]

    def up(self) -> None:
        _ = self.log.write_bytes(b"")
        self.daemon = start([self.bin / "teamtypev", *self.command()], self.log, self.folder, self.env)
        ready = "peer=" if self.name == "sharer" else "Connected"

        def started() -> bool:
            assert self.daemon
            if self.daemon.poll() is not None:
                raise AssertionError(f"the {self.program} {self.name} ended: {self.said()}")
            return re.search(ready, self.log.read_text(errors="replace"), re.IGNORECASE) is not None

        until(f"start of the {self.program} {self.name}", started, 25)

    def down(self, how: int = signal.SIGINT) -> None:
        assert self.daemon
        end(self.daemon, how)
        self.daemon = None

    def said(self) -> str:
        return re.sub(r"peer=\S+", "peer=...", self.log.read_text(errors="replace"))[-700:].strip()

    def read(self, file: str) -> str:
        try:
            return (self.folder / file).read_bytes().decode(errors="replace")
        except FileNotFoundError:
            return ""

    def append(self, file: str, line: str) -> None:
        """Another program adds a line."""
        with (self.folder / file).open("a") as out:
            _ = out.write(f"{line}\n")

    def tree(self) -> dict[str, str]:
        files: dict[str, str] = {}
        for path in sorted(self.folder.rglob("*")):
            name = path.relative_to(self.folder)
            if ".teamtypev" not in name.parts and path.is_file():
                try:
                    files[str(name)] = path.read_text(errors="replace")
                except FileNotFoundError:  # A daemon deleted it just now.
                    pass
        return files

    def everything(self) -> dict[str, str]:
        """Every byte that a refusing program must leave alone, also what TeamTypeV saved."""
        return {str(path.relative_to(self.folder)): hashlib.sha256(path.read_bytes()).hexdigest()
                for path in sorted(self.folder.rglob("*"))
                if path.is_file() and not path.is_symlink() and path.name != "perf.log"}

    def run(self, *words: str) -> tuple[int, str]:
        try:
            done = subprocess.run([self.bin / "teamtypev", *words], cwd=self.folder, env=self.env, timeout=20,
                                  capture_output=True, text=True, stdin=subprocess.DEVNULL)
        except subprocess.TimeoutExpired:
            return -1, "still running after 20 s"
        return done.returncode, done.stdout + done.stderr


def _only(options: list[str], command: str) -> list[str]:
    """`join` takes none of the network options: it has them from the address."""
    return options if command == "share" else []


class Nvim:
    def __init__(self, person: Person, plugin: str, file: str) -> None:
        self.person, self.path = person, person.folder / file
        self.socket = person.part.work / f"{person.name}.nvim"
        folder = person.part.args.old_nvim if plugin == "old" else person.part.args.new_nvim
        self.process = start(["nvim", "--headless", "--clean", "-n", "--listen", self.socket, "--cmd",
                              f"set runtimepath^={folder}", self.path], person.part.work / f"{person.name}.nvim.log",
                             person.folder, person.env)
        until("Neovim", self.socket.exists)
        time.sleep(1)

    def lua(self, body: str) -> str:
        code = self.person.part.work / f"{self.person.name}.{threading.get_ident()}.lua"
        _ = code.write_text(body)
        done = subprocess.run(["nvim", "--server", self.socket, "--remote-expr",
                               f"""luaeval("tostring((dofile(_A)))", "{code}")"""],
                              capture_output=True, text=True, timeout=10)
        assert done.returncode == 0, f"Neovim: {done.stderr}"
        return (done.stdout or done.stderr).strip("\n")

    def type(self, line: str) -> None:
        _ = self.lua(f"vim.api.nvim_buf_set_lines(0, -1, -1, true, {{'{line}'}}) return ''")

    def save(self) -> None:
        _ = self.lua("local ok, err = pcall(vim.cmd, 'write') return ok and '' or err")

    def text(self) -> str:
        return self.lua("return table.concat(vim.api.nvim_buf_get_lines(0, 0, -1, true), '\\n')")

    def messages(self) -> str:
        return self.lua("return vim.fn.execute('messages')")

    def quit(self) -> None:
        end(self.process)
        self.socket.unlink(missing_ok=True)


class Emacs:
    def __init__(self, person: Person, plugin: str, file: str) -> None:
        self.person, self.path = person, person.folder / file
        self.socket = person.part.work / f"{person.name}.emacs"
        folder = person.part.args.old_emacs if plugin == "old" else person.part.args.new_emacs
        self.process = start(["emacs", "--quick", f"--fg-daemon={self.socket}", "--directory", folder,
                              "--load", "teamtypev"], person.part.work / f"{person.name}.emacs.log",
                             person.folder, person.env)
        until("Emacs", self.socket.exists, 30)
        time.sleep(0.3)
        _ = self.eval(f'(progn (switch-to-buffer (find-file-noselect "{self.path}")) t)')
        time.sleep(1.5)

    def eval(self, form: str) -> str:
        client = shutil.which("emacsclient")
        assert client
        done = subprocess.run([client, "-s", self.socket, "--eval", form], capture_output=True, text=True, timeout=25)
        assert done.returncode == 0, f"Emacs: {done.stdout}{done.stderr}"
        return done.stdout.strip()

    def here(self, form: str) -> str:
        return self.eval(f'(with-current-buffer (get-file-buffer "{self.path}") {form})')

    def type(self, line: str) -> None:
        # As typing: a buffer that is read-only refuses.
        _ = self.here(f'(progn (goto-char (point-max)) (insert "{line}\\n") '
                      "(run-hooks 'post-command-hook) t)")

    def save(self) -> None:
        # Yes to every question, as somebody who wants the text kept.
        _ = self.here("(cl-letf (((symbol-function 'ask-user-about-supersession-threat) #'ignore) "
                      "((symbol-function 'yes-or-no-p) (lambda (&rest _) t)) "
                      "((symbol-function 'y-or-n-p) (lambda (&rest _) t))) "
                      "(condition-case err (progn (set-buffer-modified-p t) (basic-save-buffer) nil) "
                      "(error (message \"save failed: %S\" err))))")

    def text(self) -> str:
        return self.here("(princ (buffer-substring-no-properties (point-min) (point-max)))") and self.here(
            "(replace-regexp-in-string \"\\n\" \"|\" (buffer-string))")

    def messages(self) -> str:
        return self.eval('(mapconcat (lambda (n) (if (get-buffer n) (with-current-buffer n (buffer-string)) "")) '
                         "'(\"*Messages*\" \"*Warnings*\") \"\")").replace("\\n", "\n")

    def quit(self) -> None:
        end(self.process)
        self.socket.unlink(missing_ok=True)


class Typing:
    """Somebody types 1 line after another until stopped."""

    def __init__(self, editor: Nvim, mark: str) -> None:
        self.typed: list[str] = []
        self.stopped = threading.Event()

        def go() -> None:
            while not self.stopped.wait(0.07):
                line = f"{mark}{len(self.typed)};"
                try:
                    editor.type(line)
                except (AssertionError, subprocess.TimeoutExpired):
                    continue
                self.typed.append(line)

        self.thread = threading.Thread(target=go)
        self.thread.start()

    def stop(self) -> list[str]:
        self.stopped.set()
        self.thread.join()
        return self.typed


def words(text: str) -> Counter[str]:
    return Counter(re.findall(r"[\w-]+;", text))


def settle(people: list[Person], expected: dict[str, list[str]], when: str) -> None:
    """All have the same files, and each expected line is in its file exactly once."""

    def right() -> list[str]:
        wrong: list[str] = []
        trees = [person.tree() for person in people]
        for file in sorted(set().union(*trees)):
            if len({tree.get(file) for tree in trees}) > 1:
                wrong.append(f"{file} differs: " + " / ".join(repr(tree.get(file, "(none)"))[-200:] for tree in trees))
        for file, lines in expected.items():
            for person in people:
                found = words(person.read(file))
                lost = [line for line in lines if not found[line]]
                if lost:
                    wrong.append(f"{person.name} lost {len(lost)} of {len(lines)} lines of {file}: {lost[:4]}")
        for person, tree in zip(people, trees):
            for file, text in tree.items():
                twice = [word for word, n in words(text).items() if n > 1]
                if twice:
                    wrong.append(f"{person.name} has in {file} twice: {twice[:4]} ({len(twice)} lines)")
        return wrong

    end_s = time.monotonic() + 15
    while right() and time.monotonic() < end_s:
        time.sleep(0.2)
    time.sleep(1.5)
    for wrong in right():
        check(False, f"{when}: {wrong}")


def pair(part: Part) -> tuple[Person, Person]:
    """A sharer with files and a joiner that has them, both on the old program."""
    part.network()
    sharer, joiner = Person(part, "sharer"), Person(part, "joiner")
    for file, text in FILES.items():
        (sharer.folder / file).parent.mkdir(exist_ok=True)
        _ = (sharer.folder / file).write_text(text)
    sharer.up()
    address = re.search(r"peer=[^\s\x1b]+", sharer.log.read_text())
    assert address
    _ = (joiner.folder / ".teamtypev/config").write_text(address.group() + "\n")
    joiner.up()
    until("the first sync", lambda: joiner.tree() == sharer.tree(), 20)
    return sharer, joiner


def probe(editor: Nvim | Emacs, people: list[Person], line: str) -> None:
    editor.type(line)
    file = str(editor.path.relative_to(editor.person.folder))
    until(f"{line} typed in {editor.person.name}'s editor at all", lambda: all(line in p.read(file) for p in people))


def versions(person: Person, file: str) -> dict[str, str]:
    """Old versions of a file, by change id."""
    status, listed = person.run("history", "list", file)
    ids = re.findall(r"\b[0-9a-f]{8,}\b", listed)
    check(status == 0 and ids, f"history list {file} with the {person.program} program: {listed[-300:]}")
    return {change: person.run("history", "show", file, "--at", change)[1]
            for change in [*ids[:3], *ids[-3:]]}


def delete_and_rename(person: Person) -> None:
    (person.folder / "del.txt").unlink()
    _ = (person.folder / "ren.txt").rename(person.folder / "renamed.txt")


def still_gone(people: list[Person], when: str) -> None:
    for person in people:
        tree = person.tree()
        check("del.txt" not in tree and "ren.txt" not in tree, f"{when}: {person.name} has deleted files again")
        check(tree.get("renamed.txt") == "to rename\n", f"{when}: {person.name}: renamed.txt is {tree.get('renamed.txt')!r}")


def update_both(part: Part, how: str) -> None:
    sharer, joiner = pair(part)
    people = [sharer, joiner]
    editors = [Nvim(sharer, "old", "a.txt"), Nvim(joiner, "old", "b.txt")]
    probe(editors[0], people, "sharer-first;")
    probe(editors[1], people, "joiner-first;")
    delete_and_rename(sharer)
    until("the deletion and rename at the joiner",
          lambda: sorted(joiner.tree()) == ["a.txt", "b.txt", "renamed.txt", "sub/c.txt"])
    typing = [Typing(editors[0], "s-"), Typing(editors[1], "j-")]
    time.sleep(2)
    if how == "kill":
        # While both type.
        sharer.down(signal.SIGKILL)
        joiner.down(signal.SIGKILL)
        for editor in editors:
            editor.quit()
    typed = [t.stop() for t in typing]
    sure = {"a.txt": ["sharer-first;"], "b.txt": ["joiner-first;"]}
    if how != "kill":
        sure["a.txt"] += typed[0]
        sure["b.txt"] += typed[1]
        settle(people, sure, "before the update")
        for editor in editors:
            editor.quit()
        sharer.down()
        joiner.down()
    else:
        # What is in either file at the kill was saved, and must stay.
        for file in sure:
            sure[file] = sorted(words(sharer.read(file)) | words(joiner.read(file)))
        sharer.append("b.txt", "after-kill;")
        sure["b.txt"].append("after-kill;")
    old = versions(sharer, "a.txt")
    if how == "offline":
        for person, mark in ((sharer, "s"), (joiner, "j")):
            person.append("a.txt", f"{mark}-off-a;")
            person.append("sub/c.txt", f"{mark}-off-c;")
            _ = (person.folder / f"{mark}-new.txt").write_text(f"{mark}-off-new;\n")
        (sharer.folder / "b.txt").unlink()
        sure = {"a.txt": [*sure["a.txt"], "s-off-a;", "j-off-a;"], "sub/c.txt": ["s-off-c;", "j-off-c;"],
                "s-new.txt": ["s-off-new;"], "j-new.txt": ["j-off-new;"]}
    for person in people:
        person.install("new")
        person.up()
        check((person.folder / ".teamtypev/doc").is_dir(), f"{person.name}: the folder was not converted")
    settle(people, sure, "after the update")
    still_gone(people, "after the update")
    if how == "offline":
        check(all("b.txt" not in p.tree() for p in people),
              f"b.txt, deleted while nothing ran, is back: {sharer.tree().get('b.txt')!r}")
    for change, text in old.items():
        shown = sharer.run("history", "show", "a.txt", "--at", change)[1]
        check(shown == text, f"history of {change}: was {text[-100:]!r}, is {shown[-200:]!r}")
    new = [Nvim(sharer, "new", "a.txt"), Nvim(joiner, "new", "sub/c.txt")]
    probe(new[0], people, "sharer-after;")
    probe(new[1], people, "joiner-after;")


def update_one(part: Part, who: str) -> None:
    """The other keeps typing on the old program all the time."""
    sharer, joiner = pair(part)
    people = [sharer, joiner]
    updated, other = (sharer, joiner) if who == "sharer" else (joiner, sharer)
    stays = Nvim(other, "old", "a.txt")
    probe(stays, people, "other-first;")
    typing = Typing(stays, "t-")
    time.sleep(1)
    updated.down()
    delete_and_rename(updated)
    updated.append("b.txt", "while-down;")
    time.sleep(1)
    updated.install("new")
    updated.up()
    time.sleep(3)
    typed = typing.stop()
    settle(people, {"a.txt": ["other-first;", *typed], "b.txt": ["while-down;"]}, f"only the {who} updated")
    still_gone(people, f"only the {who} updated")
    here = Nvim(updated, "new", "sub/c.txt")
    probe(here, people, "updated-after;")
    probe(stays, people, "other-after;")
    if FAILURES:
        FAILURES.append(f"{updated.name} said: {updated.said()}")
        FAILURES.append(f"{other.name} said: {other.said()}")


def old_plugin(part: Part, editor: str, how: str) -> None:
    """An editor stays open with the old plugin while its daemon is replaced."""
    part.network()
    person = Person(part, "sharer")
    _ = (person.folder / "a.txt").write_text("top a\n")
    person.up()
    kind = Nvim if editor == "nvim" else Emacs
    open_editor = kind(person, "old", "a.txt")
    probe(open_editor, [person], "first;")
    typed = ["first;"]
    if how == "kill":
        # Typed right before and right after the kill.
        for n in range(8):
            open_editor.type(f"burst-{n};")
            typed.append(f"burst-{n};")
    person.down(signal.SIGKILL if how == "kill" else signal.SIGINT)
    # The installer has run before the user types on.
    person.install("new")
    refused = ""
    for line in ("unsaved-1;", "unsaved-2;"):
        try:
            open_editor.type(line)
            typed.append(line)
        except AssertionError as error:
            refused = str(error)
        time.sleep(0.5)
    time.sleep(1)
    person.up()
    end_s = time.monotonic() + 20
    while time.monotonic() < end_s and not all(line in person.read("a.txt") for line in typed):
        time.sleep(0.3)
    time.sleep(1.5)
    file, buffer, messages = person.read("a.txt"), open_editor.text(), open_editor.messages()
    told = "\n".join(line for line in messages.splitlines() if WARNING_SIGNS.search(line))[-900:]
    twice = [word for word, n in words(file).items() if n > 1]
    check(not twice, f"the file has twice: {twice}")
    lost = [line for line in typed if line not in file and line not in buffer]
    check(not lost, f"neither in the file nor in the buffer: {lost}; told: {told}")
    only_buffer = [line for line in typed if line not in file and line in buffer]
    if editor == "emacs":
        # The old plugin gives up: it must say so and what to do, and that must work.
        check(refused and re.search("lost. Restart the daemon, then reopen", told), f"not told to reopen: {told}")
        check(not only_buffer or "copy it" in told, f"only in the buffer, not told to copy: {only_buffer}; told: {told}")
        _ = open_editor.here("(progn (set-buffer-modified-p nil) (kill-buffer) t)")
        _ = open_editor.eval(f'(progn (switch-to-buffer (find-file-noselect "{open_editor.path}")) t)')
        time.sleep(1.5)
        probe(open_editor, [person], "reopened;")
        return
    check(not refused, f"typing is refused: {refused[-200:]}; told: {told}")
    if only_buffer:
        check(re.search("(?i)lost|copy|stopped|update|offline", told),
              f"only in the buffer, and the editor does not say so: {only_buffer}; told: {told}")
        open_editor.save()
        time.sleep(1.5)
        check(all(line in person.read("a.txt") for line in only_buffer),
              f"not shared with the new daemon, and a save writes none: {only_buffer}; told: {told}")


def new_plugin(part: Part, editor: str, what: str) -> None:
    """The new plugin, while the daemon or the program on PATH is still the old one."""
    part.network()
    person = Person(part, "sharer")
    _ = (person.folder / "a.txt").write_text("top a\n")
    person.up()
    if what == "olddaemon":
        person.install("new")
    open_editor = (Nvim if editor == "nvim" else Emacs)(person, "new", "a.txt")
    time.sleep(2)
    open_editor.type("typed;")
    time.sleep(1)
    open_editor.save()
    time.sleep(2)
    messages = open_editor.messages()
    told = "\n".join(line for line in messages.splitlines() if WARNING_SIGNS.search(line))[-900:]
    if what == "oldprogram":
        check(re.search("(?i)update TeamTypeV", messages), f"not told what to update; told: {told or '(nothing)'}")
    else:
        # This old daemon serves the new plugin; if it stops doing so, the plugin must say it.
        person.append("a.txt", "outside;")
        time.sleep(3)
        check("outside;" in open_editor.text() or re.search("(?i)update the TeamTypeV daemon", messages),
              f"neither shared nor told what to update; the buffer is {open_editor.text()!r}; told: {told}")
    check(words(open_editor.text())["typed;"] == 1, f"the buffer is {open_editor.text()!r}")
    file = person.read("a.txt")
    check(words(file)["typed;"] == 1, f"after a save the file is {file!r}; told: {told}")
    # What the message asks for: then all goes on.
    open_editor.quit()
    person.down()
    person.install("new")
    person.up()
    settle([person], {"a.txt": ["typed;"] if "typed;" in file else []}, "after updating")


def check_unchanged(person: Person, before: dict[str, str], who: str) -> None:
    after = person.everything()
    changed = sorted(f for f in before.keys() | after.keys() if before.get(f) != after.get(f))
    check(not changed, f"{who} changed {changed}")


def going_back(part: Part) -> None:
    sharer, joiner = pair(part)
    people = [sharer, joiner]
    for person in people:
        person.install("new")
        before = person.everything()
        status, said = person.run(*person.command())
        check(status > 0 and re.search("(?i)stop|already|running|in use", said),
              f"the new {person.name} beside the running old one: status {status}: {said[-400:]}")
        check_unchanged(person, before, f"the refused new {person.name}")
    for person in people:
        person.down()
    # Converts both folders.
    for person in people:
        person.up()
    for person in people:
        person.down()
    for person in people:
        person.install("old")
        before = person.everything()
        for command in (person.command(), ["history", "list", "a.txt"]):
            status, said = person.run(*command)
            name = f"old {' '.join(w for w in command if w in ('share', 'join', 'history'))} on a converted folder"
            check(status > 0, f"{name} did not refuse (status {status}): {said[-400:]}")
            check(re.search("(?i)newer|update|new version|later version", said),
                  f"{name} does not say why: {said.strip().splitlines()[-6:]}")
            check_unchanged(person, before, name)
    for person in people:
        person.install("new")
        person.up()
    sharer.append("a.txt", "back-s;")
    joiner.append("b.txt", "back-j;")
    settle(people, {"a.txt": ["back-s;"], "b.txt": ["back-j;"]}, "the new program again")


PARTS: dict[str, Callable[[Part], None]] = {
    **{how: lambda part, how=how: update_both(part, how) for how in ("stop", "kill", "offline")},
    **{f"only-{who}": lambda part, who=who: update_one(part, who) for who in ("sharer", "joiner")},
    **{f"old-{editor}-{how}": lambda part, editor=editor, how=how: old_plugin(part, editor, how)
       for editor in ("nvim", "emacs") for how in ("stop", "kill")},
    **{f"new-{editor}-{what}": lambda part, editor=editor, what=what: new_plugin(part, editor, what)
       for editor in ("nvim", "emacs") for what in ("olddaemon", "oldprogram")},
    "back": going_back,
}


def run_part(args: argparse.Namespace, name: str) -> int:
    work = Path(tempfile.mkdtemp(prefix="up.", dir=args.scratch))
    try:
        PARTS[name](Part(args, work))
    except Exception as error:
        where = traceback.extract_tb(error.__traceback__)
        line = next((frame.lineno for frame in reversed(where) if frame.filename == __file__), 0)
        FAILURES.append(f"stopped at line {line}: {type(error).__name__}: {error}")
    finally:
        for process in reversed(PROCESSES):
            end(process, signal.SIGTERM)
        if not args.keep:
            shutil.rmtree(work, ignore_errors=True)
    for failure in FAILURES:
        print(f"FAIL {name}: {failure}")
    if FAILURES and args.keep:
        print(f"FAIL {name}: kept {work}")
    return int(bool(FAILURES))


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    for build in ("old", "new"):
        _ = parser.add_argument(f"--{build}-program", type=Path, required=True)
        for editor in ("nvim", "emacs"):
            default = REPO / f"{editor}-plugin" if build == "new" else None
            _ = parser.add_argument(f"--{build}-{editor}", type=Path, required=build == "old", default=default,
                                    help=f"folder of the {editor} plugin")
    _ = parser.add_argument("--relay", default=shutil.which("iroh-relay"), help="the program `iroh-relay`")
    _ = parser.add_argument("--scratch", type=Path, default=Path("/tmp"), help="""folder for the shared folders, on a
                            local disk (TeamTypeV refuses network folders) and with a short path (sockets)""")
    _ = parser.add_argument("--keep", action="store_true", help="keep the folders of failed and passed parts")
    _ = parser.add_argument("--in-scope", help=argparse.SUPPRESS)
    _ = parser.add_argument("parts", nargs="*", choices=[[], *PARTS], metavar="PART", help=", ".join(PARTS))
    args = parser.parse_args()
    for key, value in vars(args).items():
        if isinstance(value, Path):
            setattr(args, key, value.resolve())
    if args.in_scope:
        return run_part(args, args.in_scope)
    argv = [word for word in sys.argv[1:] if word not in args.parts]

    def in_scope(n: int, name: str) -> int:
        unit = f"ttv-upgrade-{os.getpid()}-{n}-{name}"
        done = subprocess.run(
            ["systemd-run", "--user", "--scope", "--quiet", "--collect", f"--unit={unit}", "-p", "TasksMax=100",
             "-p", "MemoryMax=1500M", "-p", f"RuntimeMaxSec={PART_LIMIT_S + 30}", "timeout", str(PART_LIMIT_S),
             sys.executable, "-I", "-B", __file__, f"--in-scope={name}", *argv],
            env=dict(os.environ, XDG_RUNTIME_DIR=f"/run/user/{os.getuid()}"))
        _ = subprocess.run(["systemctl", "--user", "stop", f"{unit}.scope"], stderr=subprocess.DEVNULL)
        if done.returncode not in (0, 1):
            print(f"FAIL {name}: ended with status {done.returncode} (124: over {PART_LIMIT_S} s)", flush=True)
        return done.returncode

    with ThreadPoolExecutor(3) as pool:
        names = args.parts or list(PARTS)
        return int(any(list(pool.map(in_scope, range(len(names)), names))))


if __name__ == "__main__":
    raise SystemExit(main())
