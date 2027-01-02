#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 TeamTypeV contributors
#
# SPDX-License-Identifier: AGPL-3.0-or-later
"""What people do with a file in Emacs while TeamTypeV shares it, or does not. Run by `whole_product.py`.

Each case is one thing that lost, doubled or blocked text before, or an ordinary Emacs action.
`SESSION_PLUGIN` names the folder of another `teamtypev.el`, to see a case fail with it.

Tries each ordinary Emacs action that touches a buffer or file once; that is where the faults were,
not in the merge.
"""

import fcntl
import json
import os
import shutil
import signal
import socket
import subprocess
import sys
import tempfile
import threading
import time
import traceback
from collections.abc import Callable
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

LIVE = Path(__file__).resolve().parent
EMACS = os.environ.get("TEAMTYPEV_EMACS_BINARY") or shutil.which("emacs")
PLUGIN = os.environ.get("SESSION_PLUGIN") or str(LIVE.parent.parent / "emacs-plugin")
WORK = Path(tempfile.mkdtemp(prefix="es.", dir="/tmp"))
STARTED: list[subprocess.Popen[bytes]] = []
# `home` and `started`: the HOME and programs of the case that this thread runs, if it runs beside others.
HERE = threading.local()


def until(what: str, check: Callable[[], object], limit_s: float = 15) -> None:
    end = time.monotonic() + limit_s
    while not check():
        if time.monotonic() > end:
            raise AssertionError(f"no {what} after {limit_s} s")
        time.sleep(0.05)


def start(command: list[str], log: Path, cwd: Path, env: dict[str, str] | None = None) -> subprocess.Popen[bytes]:
    if home := getattr(HERE, "home", None):
        env = dict(env or os.environ, HOME=home)
    with log.open("ab") as out:
        process = subprocess.Popen(command, cwd=cwd, env=env, stdin=subprocess.DEVNULL, stdout=out,
                                   stderr=subprocess.STDOUT, start_new_session=True)
    getattr(HERE, "started", STARTED).append(process)
    return process


def stop(pid: int) -> None:
    """The process goes on for a moment after the signal, for example until a write to the disk is done."""
    os.kill(pid, signal.SIGSTOP)

    def is_stopped() -> bool:
        try:
            return all((thread / "stat").read_text().rsplit(")", 1)[1].split()[0] == "T"
                       for thread in Path(f"/proc/{pid}/task").iterdir())
        except FileNotFoundError:  # A thread just ended.
            return False

    until(f"stop of {pid}", is_stopped)


def end(process: subprocess.Popen[bytes], how: int = signal.SIGKILL) -> None:
    if process.poll() is None:
        os.killpg(process.pid, how)
        _ = process.wait(10)


class Folder:
    """A project with its daemon."""

    def __init__(self, name: str, files: dict[str, str], binary: str = "teamtypev") -> None:
        self.path = WORK / name
        (self.path / ".teamtypev").mkdir(parents=True, mode=0o700)
        for file, text in files.items():
            _ = (self.path / file).write_bytes(text.encode())
        self.binary = binary
        self.log = WORK / f"{name}.daemon.log"
        self.daemon: subprocess.Popen[bytes] | None = None

    def up(self) -> None:
        _ = self.log.write_bytes(b"")
        made = self.path / ".teamtypev/socket"
        old_socket = self.binary != "teamtypev" and not made.exists()
        self.daemon = start([self.binary, "share", "--directory", str(self.path), "--no-join-code"],
                            self.log, self.path)
        # An old daemon says nothing, but makes the socket.
        until("daemon", lambda: b"Sharing '" in self.log.read_bytes() or (old_socket and made.exists()))

    def down(self) -> None:
        assert self.daemon
        end(self.daemon)
        self.daemon = None
        time.sleep(0.5)

    def read(self, file: str) -> str:
        return (self.path / file).read_bytes().decode(errors="replace")

    def outside(self, file: str, change: Callable[[str], str]) -> None:
        """Another program changes the file."""
        _ = (self.path / file).write_bytes(change(self.read(file)).encode())

    def journals(self) -> str:
        return "".join(f.read_text() for f in (self.path / ".teamtypev/tabs").glob("*"))


class Emacs:
    def __init__(self, name: str, programs: Path | None = None) -> None:
        assert EMACS
        self.socket = WORK / f"{name}.sock"
        self.log = WORK / f"{name}.log"
        env = dict(os.environ)
        if programs:
            env["PATH"] = f"{programs}:{env['PATH']}"
        self.process = start([EMACS, "--quick", f"--fg-daemon={self.socket}", "--directory", PLUGIN,
                              "--load", "teamtypev"], self.log, WORK, env)
        until("Emacs", self.socket.exists, 40)
        time.sleep(0.2)

    def __call__(self, form: str, limit_s: float = 30) -> str:
        client = shutil.which("emacsclient", path=f"{Path(EMACS or '').parent}:{os.environ['PATH']}")
        assert client
        done = subprocess.run([client, "-s", str(self.socket), "--eval", form], capture_output=True, text=True,
                              timeout=limit_s)
        assert done.returncode == 0, f"{form}: {done.stdout}{done.stderr}"
        return done.stdout.strip()

    def within(self, file: Path, form: str, limit_s: float = 30) -> str:
        return self(f'(with-current-buffer (get-file-buffer "{file}") {form})', limit_s)

    def open(self, file: Path, shared: bool = True) -> None:
        _ = self(f'(progn (switch-to-buffer (find-file-noselect "{file}")) t)')
        if shared:
            until(f"sharing of {file.name}", lambda: self.within(file, "teamtypev--synced") == "t")
        else:
            time.sleep(1)

    def type(self, file: Path, text: str, at: str = "(point-max)") -> None:
        _ = self.within(file, f'(progn (goto-char {at}) (insert "{text}") t)')

    def text(self, file: Path) -> str:
        return self.within(file, "(save-restriction (widen) (buffer-substring-no-properties (point-min) (point-max)))")

    def has(self, file: Path, text: str) -> bool:
        return self.within(file, f'(save-excursion (save-restriction (widen) (goto-char 1) '
                                 f'(if (search-forward "{text}" nil t) t)))') == "t"

    def save(self, file: Path) -> None:
        _ = self.within(file, "(progn (set-buffer-modified-p t) (let ((inhibit-message nil)) (save-buffer)) t)")

    def messages(self) -> str:
        return self('(mapconcat (lambda (name) (if (get-buffer name) (with-current-buffer name (buffer-string)) "")) '
                    '(list "*Messages*" "*Warnings*") "")')


def check(condition: bool, told: object) -> None:
    if not condition:
        raise AssertionError(str(told))


def both_ways(folder: Folder, emacs: Emacs, name: str, mark: str) -> None:
    """The buffer is still shared: what it gets and what it gives arrive."""
    file = folder.path / name
    emacs.type(file, f"mine{mark} ")
    until(f"mine{mark} on disk", lambda: f"mine{mark}" in folder.read(name))
    folder.outside(name, lambda text: text + f"theirs{mark}\n")
    until(f"theirs{mark} in the buffer", lambda: emacs.has(file, f"theirs{mark}"))


def once(text: str, *words: str) -> None:
    for word in words:
        check(text.count(word) == 1, f"{word!r} is there {text.count(word)} times in {text!r}")


def shared(name: str, files: dict[str, str]) -> tuple[Folder, Emacs, Path]:
    folder = Folder(name, files)
    folder.up()
    emacs = Emacs(name)
    file = folder.path / next(iter(files))
    emacs.open(file)
    return folder, emacs, file


def revert() -> None:
    folder, emacs, file = shared("revert", {"a.txt": "hello\n"})
    for i in "12":
        _ = emacs.within(file, "(progn (revert-buffer t t) t)")
        until("sharing after a revert", lambda: emacs.within(file, "teamtypev--synced") == "t")
        both_ways(folder, emacs, "a.txt", i)


def raw_bytes_wait_until_mended() -> None:
    """Emacs cannot send them: it says so, and nothing others typed counts as deleted."""
    folder, emacs, file = shared("rawbytes", {"a.txt": "alpha\n"})
    _ = emacs.within(file, "(progn (goto-char 1) (insert (string-to-multibyte (unibyte-string 240 159 146)) 10) t)")
    until("the warning", lambda: "line 1 holds bytes that are not UTF-8" in emacs.messages())
    folder.outside("a.txt", lambda old: old + "theirs\n")
    time.sleep(1)
    asked = save_answering(emacs, file, "nil")
    check("overwrites what others typed" in asked, asked)
    check(folder.read("a.txt") == "alpha\ntheirs\n", folder.read("a.txt"))
    pid = client_pid(emacs, file)
    os.kill(pid, signal.SIGKILL)
    time.sleep(3)
    check(client_pid(emacs, file) != pid, "no other client")
    _ = emacs.within(file, "(progn (delete-region 1 (progn (goto-char 1) (forward-line) (point))) t)")
    until("theirs in the buffer", lambda: emacs.has(file, "theirs"))
    emacs.save(file)
    check(folder.read("a.txt") == "alpha\ntheirs\n", folder.read("a.txt"))
    both_ways(folder, emacs, "a.txt", "1")


def refused_resume_deletes_no_text_of_others() -> None:
    """The client, which did not get what others typed, is killed and its journal is gone: the buffer
    is not shared again by itself."""
    folder, emacs, file = shared("refused", {"a.txt": "alpha\n"})
    pid = client_pid(emacs, file)
    stop(pid)
    folder.outside("a.txt", lambda old: old + "theirs\n")
    emacs.type(file, "mine")
    time.sleep(1)
    for journal in (folder.path / ".teamtypev/tabs").glob("*"):
        journal.unlink()
    os.kill(pid, signal.SIGKILL)
    until("the warning", lambda: "is no longer shared" in emacs.messages())
    time.sleep(3)
    check(folder.read("a.txt") == "alpha\ntheirs\n", folder.read("a.txt"))
    check(emacs.has(file, "mine") and emacs.within(file, "teamtypev--synced") == "nil", emacs.text(file))
    check("M-x revert-buffer takes it" in emacs.messages(), emacs.messages())


def resumes_after_connected(name: str) -> Path:
    """Programs whose client gets an `open` that resumes only once it has said that it is connected."""
    programs = WORK / f"late-resume-{name}"
    programs.mkdir()
    real = shutil.which("teamtypev")
    _ = (programs / "teamtypev").write_text(f"""#!{sys.executable}
import os, subprocess, sys, threading
if "client" not in sys.argv:
    os.execv({real!r}, sys.argv)
client = subprocess.Popen([{real!r}, *sys.argv[1:]], stdin=subprocess.PIPE, stdout=subprocess.PIPE)
connected = threading.Event()
def answer():
    while said := client.stdout.read1():
        sys.stdout.buffer.write(said)
        sys.stdout.buffer.flush()
        if b'"up":true' in said:
            connected.set()
threading.Thread(target=answer).start()
while header := sys.stdin.buffer.readline():
    length = int(header.split(b":")[1])
    _ = sys.stdin.buffer.readline()
    body = sys.stdin.buffer.read(length)
    if b'"resume"' in body:
        _ = connected.wait(10)
    client.stdin.write(header + b"\\r\\n" + body)
    client.stdin.flush()
client.stdin.close()
""")
    (programs / "teamtypev").chmod(0o755)
    return programs


def refused_resume_of_a_saved_buffer_takes_the_file(first: str) -> None:
    """A buffer without unsaved text has nothing to lose: it takes the file's and is shared again,
    whether the next client says `first` that the resume is refused or that it is connected."""
    folder = Folder(f"stale-{first}", {"a.txt": "alpha\n"})
    folder.up()
    emacs = Emacs(f"stale-{first}", resumes_after_connected(first) if first == "connected" else None)
    file = folder.path / "a.txt"
    emacs.open(file)
    # A buffer that never reported anything is resumed all the same.
    emacs.type(file, "mine\\n")
    emacs.save(file)
    pid = client_pid(emacs, file)
    stop(pid)
    folder.outside("a.txt", lambda old: old + "theirs\n")
    time.sleep(1)
    for journal in (folder.path / ".teamtypev/tabs").glob("*"):
        journal.unlink()
    if first == "stopped":
        folder.down()
    os.kill(pid, signal.SIGKILL)
    until("the warning", lambda: "is no longer shared" in emacs.messages())
    if first == "stopped":
        folder.up()
    until("theirs in the shared buffer", lambda: emacs.has(file, "theirs")
          and emacs.within(file, "teamtypev--synced") == "t")
    both_ways(folder, emacs, "a.txt", "1")
    once(folder.read("a.txt"), "alpha", "mine\n", "theirs\n")


def indirect_buffer() -> None:
    folder, emacs, file = shared("indirect", {"a.txt": "* one\nbody\n"})
    _ = emacs.within(file, '(progn (clone-indirect-buffer "ind" nil) t)')
    _ = emacs('(with-current-buffer "ind" (goto-char (point-max)) (insert "indirect ") t)')
    until("what was typed in the indirect buffer", lambda: "indirect " in folder.read("a.txt"))
    both_ways(folder, emacs, "a.txt", "1")
    _ = emacs('(progn (kill-buffer "ind") t)')
    both_ways(folder, emacs, "a.txt", "2")


def saved_without_a_daemon() -> None:
    folder = Folder("nodaemon", {"a.txt": "hello\n", ".env": "SECRET=1\n", ".gitignore": ".env\n"})
    emacs = Emacs("nodaemon")
    for name in ["a.txt", ".env"]:
        file = folder.path / name
        emacs.open(file, shared=False)
        emacs.type(file, "typed\\n")
        time.sleep(0.5)
        emacs.save(file)
        check("typed" in folder.read(name), f"{name} was not saved: {folder.read(name)!r}")
    check("SECRET" not in folder.journals(), "an ignored file is in a journal")
    folder.up()
    time.sleep(1.5)
    file = folder.path / ".env"
    emacs.type(file, "more\\n")
    emacs.save(file)
    check("more" in folder.read(".env"), "an ignored file cannot be saved with a daemon")
    check("SECRET" not in folder.journals(), "an ignored file is in a journal")
    until("the other file is shared", lambda: emacs.within(folder.path / "a.txt", "teamtypev--synced") == "t")
    once(folder.read("a.txt"), "typed", "hello")


def saved_while_the_daemon_is_away() -> None:
    folder, emacs, file = shared("away", {"a.txt": "alpha\nbeta\n"})
    folder.down()
    emacs.type(file, "typed while away\\n")
    time.sleep(0.5)
    emacs.save(file)
    check("typed while away" in folder.read("a.txt"), f"not saved: {folder.read('a.txt')!r} {emacs.messages()}")
    check("is not saved" not in emacs.messages(), f"a save failed: {emacs.messages()}")
    emacs.type(file, "and again\\n")
    emacs.save(file)
    # At once, while the daemon that the client ran for the first save may still be there.
    for i in range(5):
        emacs.type(file, f"more{i}\\n")
        emacs.save(file)
    check("is not saved" not in emacs.messages(), f"a save failed: {emacs.messages()}")
    folder.up()
    both_ways(folder, emacs, "a.txt", "1")
    once(folder.read("a.txt"), "typed while away", "and again", "alpha", *[f"more{i}" for i in range(5)])


def left(how: str, other: str) -> None:
    name = f"left-{how}-{other}"
    folder, emacs, file = shared(name, {"a.txt": "alpha\nbeta\n", "b.txt": "b\n"})
    folder.down()
    emacs.type(file, "IMPORTANT\\n")
    time.sleep(0.5)
    if how == "kill":
        end(emacs.process)
    else:
        try:
            _ = emacs("(cl-letf (((symbol-function 'yes-or-no-p) (lambda (&rest _) t)) "
                      "((symbol-function 'save-some-buffers) #'ignore)) (save-buffers-kill-emacs))", limit_s=10)
        except (AssertionError, subprocess.TimeoutExpired):
            pass
    time.sleep(3)
    if other == "same":
        folder.outside("a.txt", lambda text: text + "IMPORTANT\n")
    elif other == "rewrite":
        _ = (folder.path / "a.txt").write_text("another branch\n")
    folder.up()
    next_emacs = Emacs(f"{name}-next")
    next_emacs.open(folder.path / "b.txt")
    time.sleep(3)
    text = folder.read("a.txt")
    kept = "".join(f.read_text() for f in folder.path.glob(".teamtypev/trash/**/*") if f.is_file())
    if how == "quit":
        check(("IMPORTANT" in text) == (other == "same"), f"a quit without saving: {text!r}")
    elif other == "none":
        once(text, "IMPORTANT", "alpha")
    elif other == "same":
        once(text, "IMPORTANT", "alpha")
    else:
        check(text == "another branch\n", f"old text went into a replaced file: {text!r}")
        check("IMPORTANT" in kept, f"the text is lost: {kept!r}")
        check("was not put into" in next_emacs.messages(), f"not told: {next_emacs.messages()}")
        # As Emacs prints a string: a line break as backslash and `n`.
        warned = next_emacs('(with-current-buffer "*Warnings*" (buffer-substring-no-properties 1 (point-max)))')
        check("\\n  IMPORTANT" in warned.partition("Not in the file: ")[2], f"lines not named: {warned}")
    check("IMPORTANT" not in folder.journals(), "the journal stays")


def deleted_while_the_daemon_is_away() -> None:
    folder, emacs, file = shared("deleted", {"a.txt": "alpha\n"})
    folder.down()
    file.unlink()
    folder.up()
    until("told", lambda: "no longer shared" in emacs.messages())
    time.sleep(3)
    check(not file.exists(), "created again")
    emacs.type(file, "typed\\n")
    emacs.save(file)
    check("typed" in folder.read("a.txt"), "not saved")
    until("sharing again", lambda: emacs.within(file, "teamtypev--synced") == "t")
    both_ways(folder, emacs, "a.txt", "1")


def daemon_updated() -> None:
    old = os.environ.get("SESSION_OLD_TEAMTYPEV")
    if not old:
        return
    folder = Folder("old", {"a.txt": "hello\n"}, binary=old)
    folder.up()
    emacs = Emacs("old")
    file = folder.path / "a.txt"
    emacs.open(file, shared=False)
    folder.down()
    folder.binary = "teamtypev"
    folder.up()
    until("sharing with the new daemon", lambda: emacs.within(file, "teamtypev--synced") == "t")
    both_ways(folder, emacs, "a.txt", "1")


def full_disk() -> None:
    """A limit on the size of the client's files stands in for a full disk."""
    programs = WORK / "limited"
    programs.mkdir()
    real = shutil.which("teamtypev")
    _ = (programs / "teamtypev").write_text(
        f'#!/bin/sh\nif [ "$1" = client ]; then trap "" XFSZ; ulimit -f 16; fi\nexec {real} "$@"\n')
    (programs / "teamtypev").chmod(0o755)
    folder = Folder("full", {"a.txt": "x" * 3000 + "\n"})
    folder.up()
    emacs = Emacs("full", programs)
    file = folder.path / "a.txt"
    emacs.open(file)
    for i in range(40):
        emacs.type(file, f"w{i} " + "y" * 300 + " ")
        time.sleep(0.2)
    time.sleep(2)
    check("journal cannot be written" in emacs.messages(), f"not told why: {emacs.messages()[-600:]}")
    check(emacs.within(file, "buffer-read-only") == "nil", "read-only")
    _ = emacs.within(file, "(progn (set-buffer-modified-p t) (cl-letf (((symbol-function 'ask-user-about-supersession-threat) #'ignore) ((symbol-function 'yes-or-no-p) (lambda (&rest _) t))) (basic-save-buffer)) t)")
    once(folder.read("a.txt"), "w39 ")


def two_emacs() -> None:
    folder, first, file = shared("two", {"a.txt": "one\ntwo\n"})
    second = Emacs("two-b")
    second.open(file)
    first.type(file, "first ", "1")
    second.type(file, "second ")
    until("both", lambda: first.has(file, "second") and second.has(file, "first"))
    folder.down()
    first.type(file, "while ", "1")
    first.save(file)
    folder.up()
    until("the other has it", lambda: second.has(file, "while "))
    once(folder.read("a.txt"), "first", "second", "while")


def ended_during_a_patch(how: str) -> None:
    """Emacs ends while the text of another's patch is in the buffer and `applied` is not said."""
    folder, victim, file = shared(f"patch-{how}", {"a.txt": "seed\n"})
    other = Emacs(f"patch-{how}-b")
    other.open(file)
    held = "(kill-emacs)" if how == "kill" else '(progn (write-region "" nil (concat (buffer-file-name) ".held")) (sleep-for 5))'
    _ = victim(f"""(progn (advice-add 'teamtypev--apply-delta :filter-return
        (lambda (new) (when (string-match-p "theirs" (or new "")) {held}) new)) t)""")
    other.type(file, "theirs\\n")
    if how != "kill":
        until("the patch in the buffer", lambda: Path(f"{file}.held").exists())
        victim.process.send_signal(signal.SIGTERM)
    _ = victim.process.wait(20)
    # Whatever the ended editor reported is through once something typed after it is on disk.
    other.type(file, "after ")
    until("typed after", lambda: "after " in folder.read("a.txt"))
    time.sleep(1)
    once(folder.read("a.txt"), "theirs")
    once(other.text(file), "theirs")


def edits_of_another(folder: Folder, name: str, n_edits: int) -> None:
    """Another editor of the daemon types `n_edits` times at the start of `name`, 1 edit each."""
    uri = f"file://{folder.path / name}"
    open_params = {"uri": uri, "content": folder.read(name), "daemonWrites": True}
    place = {"line": 0, "character": 0}
    edit = {"uri": uri, "revision": 0, "delta": [{"range": {"start": place, "end": place}, "replacement": "x"}]}
    with socket.socket(socket.AF_UNIX) as other:
        other.connect(str(folder.path / ".teamtypev/socket"))
        answers = other.makefile("r")
        for message in [{"id": 1, "method": "open", "params": open_params},
                        *[{"method": "edit", "params": edit}] * (n_edits - 1),
                        {"id": 2, "method": "edit", "params": edit}]:
            other.sendall((json.dumps({"jsonrpc": "2.0", **message}) + "\n").encode())
            if "id" in message:
                check(any(json.loads(line).get("id") == message["id"] for line in answers), "no answer")


def stopped_while_another_typed() -> None:
    """What Emacs missed while stopped reaches it joined, not as one change after another."""
    folder, emacs, file = shared("stopped", {"a.txt": "seed\n"})
    _ = emacs.within(file, "(progn (setq-local test-n-changes 0) (add-hook 'after-change-functions "
                           "(lambda (&rest _) (setq test-n-changes (1+ test-n-changes))) nil t) t)")
    emacs.process.send_signal(signal.SIGSTOP)
    edits_of_another(folder, "a.txt", 100)
    time.sleep(1)
    emacs.process.send_signal(signal.SIGCONT)
    until("what Emacs missed", lambda: emacs.has(file, "x" * 100 + "seed"))
    n_changes = int(emacs.within(file, "test-n-changes"))
    check(n_changes <= 8, f"the text changed {n_changes} times")


def crlf_and_no_utf_8() -> None:
    folder, emacs, file = shared("crlf", {"a.txt": "one\r\ntwo\r\n"})
    both = folder.path / "a.txt"
    emacs.type(file, "typed\\n")
    until("CRLF typed", lambda: "typed\r\n" in folder.read("a.txt"))
    folder.down()
    emacs.type(file, "away\\n")
    emacs.save(file)
    check(both.read_bytes() == b"one\r\ntwo\r\ntyped\r\naway\r\n", both.read_bytes())
    latin = folder.path / "latin.txt"
    _ = latin.write_bytes(b"caf\xe9\n")
    folder.up()
    emacs.open(latin, shared=False)
    emacs.type(latin, "typed\\n")
    emacs.save(latin)
    check(latin.read_bytes() == b"caf\xe9\ntyped\n", latin.read_bytes())


def narrowed_two_windows_and_major_mode() -> None:
    folder, emacs, file = shared("narrow", {"a.txt": "one\ntwo\nthree\n"})
    _ = emacs.within(file, "(progn (split-window) (narrow-to-region 5 9) t)")
    emacs.type(file, "narrow ")
    until("typed while narrowed", lambda: "narrow " in folder.read("a.txt"))
    _ = emacs.within(file, "(progn (widen) (text-mode) t)")
    both_ways(folder, emacs, "a.txt", "1")
    once(folder.read("a.txt"), "one", "two", "three", "narrow")


def renamed() -> None:
    """`write-file`, `rename-visited-file` and a rename as Dired does it."""
    folder, emacs, file = shared("renamed", {"a.txt": "hello\n"})
    forms = ['(progn (write-file "{}") t)', '(progn (rename-visited-file "{}") t)',
             '(let ((old buffer-file-name)) (rename-file old "{0}") (set-visited-file-name "{0}" nil t) t)']
    for i, form in enumerate(forms):
        to = folder.path / f"renamed{i}.txt"
        _ = emacs.within(file, form.format(to))
        file = to
        until(f"sharing of {to.name}", lambda: emacs.within(file, "teamtypev--synced") == "t")
        both_ways(folder, emacs, to.name, str(i))


def auto_revert_save_and_delete() -> None:
    folder, emacs, file = shared("actions", {"a.txt": "hello\n"})
    _ = emacs("(progn (setq auto-revert-interval 0.2) (global-auto-revert-mode 1) t)")
    both_ways(folder, emacs, "a.txt", "1")
    time.sleep(0.7)
    both_ways(folder, emacs, "a.txt", "2")
    emacs.save(file)
    emacs.save(file)
    left_over = sorted(f.name for f in folder.path.iterdir() if f.name.startswith(("#", ".#")) or f.name.endswith("~"))
    check(not left_over, f"Emacs's own files are shared: {left_over}")
    (folder.path / "a.txt").unlink()
    time.sleep(1.5)
    emacs.type(file, "after deletion ")
    emacs.save(file)
    until("the file again", lambda: (folder.path / "a.txt").exists() and "after deletion" in folder.read("a.txt"))


def vc_revert_and_recover_file() -> None:
    folder, emacs, file = shared("vc", {"a.txt": "committed\n"})
    git = ["git", "-C", str(folder.path), "-c", "user.name=a", "-c", "user.email=a@example.org"]
    for command in [["init", "-q"], ["add", "a.txt"], ["commit", "-qm", "a"]]:
        _ = subprocess.run(git + command, check=True, capture_output=True, timeout=20)
    emacs.type(file, "uncommitted\n")
    emacs.save(file)
    _ = emacs.within(file, "(progn (require 'vc) (vc-file-clearprops buffer-file-name) (vc-refresh-state) "
                           "(cl-letf (((symbol-function 'yes-or-no-p) (lambda (&rest _) t)) "
                           "((symbol-function 'y-or-n-p) (lambda (&rest _) t))) (vc-revert)) t)")
    until("the committed text", lambda: folder.read("a.txt") == "committed\n")
    until("sharing again", lambda: emacs.within(file, "teamtypev--synced") == "t")
    both_ways(folder, emacs, "a.txt", "1")
    # What a crashed Emacs had auto-saved, taken back with `recover-file`.
    _ = (folder.path / "#a.txt#").write_text("recovered\n")
    _ = emacs(f'(cl-letf (((symbol-function (quote yes-or-no-p)) (lambda (&rest _) t))) '
              f'(recover-file "{file}") t)')
    until("sharing after recovery", lambda: emacs.within(file, "teamtypev--synced") == "t")
    until("the recovered text", lambda: folder.read("a.txt") == "recovered\n")
    both_ways(folder, emacs, "a.txt", "2")


def one_mebibyte_reports_only_what_changed() -> None:
    line = "line lorem ipsum dolor sit amet consectetur\n"
    folder, emacs, file = shared("big", {"a.txt": line * 24000})
    # What Emacs itself needs: the rest depends on how the program was built.
    busy_s = float(emacs.within(file, '(let ((start (float-time))) (goto-char (point-max)) '
                                      '(dotimes (_ 20) (insert "Q") (teamtypev--report)) (- (float-time) start))', 120))
    until("20 keys", lambda: folder.read("a.txt").endswith("Q" * 20), 60)
    check(busy_s < 1, f"20 keys in 1 MB kept Emacs busy for {busy_s:.1f} s")


def save_command(folder: Folder, message: dict[str, object], cut: int = 0) -> int:
    body = json.dumps(message).encode()
    framed = b"Content-Length: %d\r\n\r\n" % len(body) + body[:len(body) - cut]
    command = ["teamtypev", "save", "--directory", str(folder.path), str(folder.path / "a.txt")]
    return subprocess.run(command, input=framed, timeout=40, capture_output=True).returncode


def hold_the_store(folder: Folder, then: Callable[[], None] = lambda: None) -> threading.Thread:
    """Have the store's lock for 4 s, as a daemon that starts or ends, then do `then`. The marker of
    a saving client goes meanwhile, as when another such client ends."""
    held = (folder.path / ".teamtypev/doc/lock").open("w")
    fcntl.flock(held, fcntl.LOCK_EX)

    def release() -> None:
        end = time.monotonic() + 4
        while time.monotonic() < end:
            (folder.path / ".teamtypev/doc/saving").unlink(missing_ok=True)
            time.sleep(0.05)
        held.close()
        then()

    thread = threading.Thread(target=release)
    thread.start()
    return thread


def saved_while_the_store_is_taken(daemon_starts: bool) -> None:
    """The save waits for the store, and does not fail because another has it for a moment."""
    folder, emacs, file = shared(f"taken-{daemon_starts}", {"a.txt": "alpha\n"})
    folder.down()
    emacs.type(file, "typed\\n")
    holder = hold_the_store(folder, folder.up if daemon_starts else lambda: None)
    began = time.monotonic()
    asked = save_answering(emacs, file, "nil")
    check(asked == "nil" and not modified(emacs, file), f"not saved: {asked} {emacs.messages()}")
    check(time.monotonic() - began < 15, "waited too long")
    holder.join()
    if not daemon_starts:
        folder.up()
    typed_once(folder, emacs)


def an_editor_without_a_session_saves() -> None:
    """`teamtypev save`, for other editors: after the daemon saved a word and before it could say so."""
    folder = Folder("command", {"a.txt": "alpha\n"})
    folder.up()
    end_of_alpha = {"line": 1, "character": 0}
    editor = socket.socket(socket.AF_UNIX)
    editor.connect(str(folder.path / ".teamtypev/socket"))
    uri = (folder.path / "a.txt").as_uri()
    for i, (method, params) in enumerate([
            ("open", {"uri": uri, "content": "alpha\n", "daemonWrites": True, "session": "s"}),
            ("edit", {"uri": uri, "revision": 0, "session": "s", "n": 1,
                      "delta": [{"range": {"start": end_of_alpha, "end": end_of_alpha}, "replacement": "word\n"}]})]):
        message = {"jsonrpc": "2.0", "id": i, "method": method, "params": params}
        editor.sendall(json.dumps(message).encode() + b"\n")
    until("the word on disk", lambda: folder.read("a.txt") == "alpha\nword\n")
    time.sleep(1)
    folder.down()
    editor.close()
    saving = {"base": "alpha\n", "text": "alpha\nword\nmore\n", "session": "run 1",
              "sent": [{"session": "s", "n": 1, "text": "alpha\nword\n"}]}
    check(save_command(folder, saving, cut=5) != 0, "cut-off input was taken")
    check(folder.read("a.txt") == "alpha\nword\n", f"cut-off input changed the file: {folder.read('a.txt')!r}")
    holder = hold_the_store(folder)
    check(save_command(folder, saving) == 0, "not saved without a daemon")
    holder.join()
    check(folder.read("a.txt") == "alpha\nword\nmore\n", f"{folder.read('a.txt')!r}")
    folder.up()
    folder.outside("a.txt", lambda text: "first\n" + text)
    time.sleep(1.5)
    # As if the editor had not learned that the first run succeeded.
    saving["sent"].append({"session": "run 1", "n": 1, "text": saving["text"]})
    saving |= {"text": "alpha\nword\nmore\nlast\n", "session": "run 2"}
    check(save_command(folder, saving) == 0, "not saved with a daemon")
    until("both", lambda: folder.read("a.txt") == "first\nalpha\nword\nmore\nlast\n")


def save_answering(emacs: Emacs, file: Path, answer: str) -> str:
    """`save-buffer`, with `answer` to whatever Emacs asks; what it asked."""
    return emacs.within(file, f"""(let (asked)
      (cl-letf (((symbol-function 'yes-or-no-p) (lambda (question) (setq asked question) {answer}))
                ((symbol-function 'y-or-n-p) (lambda (question) (setq asked question) {answer})))
        (set-buffer-modified-p t)
        (condition-case nil (save-buffer) (error nil) (user-error nil)))
      asked)""", 60)


def typed_once(folder: Folder, emacs: Emacs) -> None:
    """In the file, in the buffer and in another editor, also once all has settled."""
    file = folder.path / "a.txt"
    second = Emacs(f"second-{folder.path.name}")
    second.open(file)
    time.sleep(3)
    for text in [folder.read("a.txt"), emacs.text(file), second.text(file)]:
        once(text, "alpha", "typed")


def client_pid(emacs: Emacs, file: Path) -> int:
    return int(emacs.within(file, "(process-id (jsonrpc--process (plist-get teamtypev--client :connection)))"))


def modified(emacs: Emacs, file: Path) -> bool:
    return emacs.within(file, "(buffer-modified-p)") == "t"


def saved_while_the_daemon_hangs() -> None:
    """The save fails and nothing is written beside the daemon, which gets the text when it goes on."""
    folder, emacs, file = shared("hangs", {"a.txt": "alpha\n"})
    assert folder.daemon
    stop(folder.daemon.pid)
    emacs.type(file, "typed\\n")
    folder.outside("a.txt", lambda text: text + "another's\n")
    for limit_s in [22, 6]:
        began = time.monotonic()
        asked = save_answering(emacs, file, "nil")
        check(time.monotonic() - began < limit_s, f"waited more than {limit_s} s")
        check("What you typed is kept.  Write it anyway?" in asked, f"not asked: {asked}")
        check(modified(emacs, file), "claims to be saved")
    check(folder.read("a.txt") == "alpha\nanother's\n", folder.read("a.txt"))
    os.killpg(folder.daemon.pid, signal.SIGCONT)
    time.sleep(2)
    check(save_answering(emacs, file, "nil") == "nil" and not modified(emacs, file), "not saved")
    typed_once(folder, emacs)
    once(folder.read("a.txt"), "another's")


def client_hangs() -> None:
    folder, emacs, file = shared("stuck", {"a.txt": "alpha\n"})
    pid = client_pid(emacs, file)
    stop(pid)
    emacs.type(file, "typed\\n")
    asked = save_answering(emacs, file, "nil")
    check(asked == "nil" and not modified(emacs, file), f"not saved: {asked} {emacs.messages()}")
    check(client_pid(emacs, file) != pid, "the client was not replaced")
    typed_once(folder, emacs)


def ended_while_saving(who: str) -> None:
    """The one that the save waits for is killed: the save ends well all the same."""
    folder, emacs, file = shared(f"ended-{who}", {"a.txt": "alpha\n"})
    assert folder.daemon
    # Emacs sees that a client is stopped, so here the daemon keeps the save waiting.
    client = client_pid(emacs, file)
    stop(folder.daemon.pid)
    emacs.type(file, "typed\\n")
    asked: list[str] = []
    saving = threading.Thread(target=lambda: asked.append(save_answering(emacs, file, "nil")))
    saving.start()
    time.sleep(1)
    if who == "daemon":
        folder.down()
        folder.up()
    else:
        os.kill(client, signal.SIGKILL)
        os.kill(folder.daemon.pid, signal.SIGCONT)
    saving.join(40)
    check(asked == ["nil"] and not modified(emacs, file), f"not saved: {asked} {emacs.messages()}")
    typed_once(folder, emacs)


def give_up(emacs: Emacs, file: Path) -> None:
    """Kill the client until the plugin starts no more."""
    # In 1 form: between 2, another client may take the place of the one asked about. One that is killed
    # before it answered `hello` counts as one that does not start.
    ready = ("(if (plist-get teamtypev--client :ready) "
             "(process-id (jsonrpc--process (plist-get teamtypev--client :connection))) 0)")
    pid = 0
    for _ in range(4):
        until("a new client", lambda: int(emacs.within(file, ready)) not in [0, pid])
        pid = int(emacs.within(file, ready))
        os.kill(pid, signal.SIGKILL)
    until("given up", lambda: "keeps ending" in emacs.messages())


def client_gives_up(daemon: str) -> None:
    """A client that keeps ending: only the user's own typing reached the file, so nothing is asked, and no
    later Emacs says that the file lacks what it has."""
    name = f"gives-up-{daemon}"
    folder, emacs, file = shared(name, {"a.txt": "alpha\n"})
    emacs.type(file, "first\n")
    until("first on disk", lambda: "first" in folder.read("a.txt"))
    if daemon == "down":
        folder.down()
    emacs.type(file, "typed\n")
    time.sleep(0.5)
    give_up(emacs, file)
    emacs.type(file, "late\n")
    asked = save_answering(emacs, file, "nil")
    check(asked == "nil" and not modified(emacs, file), f"asked: {asked}")
    end(emacs.process)
    if daemon == "down":
        folder.up()
    later = Emacs(f"{name}-later")
    later.open(folder.path / "a.txt", shared=False)
    time.sleep(4)
    check("put into" not in later.messages(), later.messages())
    once(folder.read("a.txt"), "alpha", "first", "typed", "late")


def all_saved_while_the_daemon_hangs() -> None:
    """Saving several waits once, not for each, and the answer yes writes them."""
    names = ["a.txt", "b.txt", "c.txt"]
    folder, emacs, _ = shared("wqa-hung", {name: "alpha\n" for name in names})
    assert folder.daemon
    for name in names:
        emacs.open(folder.path / name)
    stop(folder.daemon.pid)
    for name in names:
        emacs.type(folder.path / name, "typed\\n")
    began = time.monotonic()
    _ = emacs("(cl-letf (((symbol-function 'yes-or-no-p) (lambda (&rest _) t))) (save-some-buffers t) t)", 60)
    check(time.monotonic() - began < 25, "waited for each file")
    for name in names:
        once(folder.read(name), "alpha", "typed")
        check(not modified(emacs, folder.path / name), f"{name} still modified")
    os.killpg(folder.daemon.pid, signal.SIGCONT)


def asked_before_overwriting(how: str) -> None:
    """The save fails after another program changed the file: Emacs asks, as it does without the plugin."""
    name = f"ask-{how}"
    folder, emacs, file = shared(name, {"a.txt": "one\ntwo\n"})
    assert folder.daemon
    if how == "hung":
        stop(folder.daemon.pid)
    else:
        folder.down()
        (folder.path / ".teamtypev/doc/store").chmod(0o000)
    emacs.type(file, "mine\\n")
    folder.outside("a.txt", lambda text: "NEWER\n" + text)
    asked = save_answering(emacs, file, "nil")
    check("Write it anyway" in asked, f"not asked: {asked}")
    check(folder.read("a.txt") == "NEWER\none\ntwo\n", f"overwritten: {folder.read('a.txt')!r}")
    _ = save_answering(emacs, file, "t")
    check(folder.read("a.txt") == "one\ntwo\nmine\n", f"not saved when wanted: {folder.read('a.txt')!r}")
    until("journal without what is saved", lambda: "mine" not in folder.journals())


def write_protected() -> None:
    folder, emacs, file = shared("protected", {"a.txt": "one\n"})
    folder.down()
    (folder.path / "a.txt").chmod(0o444)
    emacs.type(file, "mine\\n")
    asked = save_answering(emacs, file, "nil")
    check("write-protected" in asked, f"not asked: {asked}")
    check(folder.read("a.txt") == "one\n", "written")


def changed_without_a_hook() -> None:
    folder, emacs, file = shared("hookless", {"a.txt": "aaa bbb\nccc ddd\n"})
    forms = [
        "(progn (let ((inhibit-modification-hooks t)) (upcase-region 1 4)) (goto-char (point-max)) (insert \"x\\n\"))",
        "(let ((i (make-indirect-buffer (current-buffer) \"plain\" nil))) (with-current-buffer i (upcase-region 5 8)) "
        "(goto-char (point-max)) (insert \"y\\n\"))",
        "(let ((inhibit-modification-hooks t)) (upcase-region 9 12))",
    ]
    for form in forms:
        _ = emacs.within(file, f"(progn {form} t)")
        time.sleep(0.5)
        emacs.save(file)
        check(folder.read("a.txt") == emacs.text(file)[1:-1].replace("\\n", "\n"),
              f"after {form}: file {folder.read('a.txt')!r}, buffer {emacs.text(file)}")
    # The end-to-end check alone: the client is made to have another text than the buffer.
    _ = emacs.within(file, "(progn (let ((inhibit-modification-hooks t)) (upcase-region 13 16)) "
                           "(setq teamtypev--tick (buffer-chars-modified-tick) "
                           "teamtypev--hooked-tick (buffer-chars-modified-tick)) t)")
    emacs.save(file)
    check("CCC DDD" in folder.read("a.txt"), f"save said success: {folder.read('a.txt')!r}")


def ended_by_a_signal(how: int) -> None:
    """A logout or a closed terminal, with no daemon: nobody chose to discard anything."""
    name = f"signal-{how}"
    folder, emacs, file = shared(name, {"a.txt": "alpha\n", "b.txt": "b\n"})
    folder.down()
    emacs.type(file, "UNSAVED\\n")
    time.sleep(0.5)
    # The signal goes to Emacs alone. A process that nobody waited for counts as running.
    os.kill(int(emacs("(emacs-pid)")), how)
    _ = emacs.process.wait(10)
    time.sleep(3)
    check("UNSAVED" in folder.journals(), f"the journal is gone: {folder.journals()!r}")
    folder.up()
    next_emacs = Emacs(f"{name}-next")
    next_emacs.open(folder.path / "b.txt")
    until("the unsaved text", lambda: folder.read("a.txt") == "alpha\nUNSAVED\n")


def a_save_that_cannot_be_stored_ends() -> None:
    """A limit on the size of files stands in for a full disk."""
    folder = Folder("unstorable", {"a.txt": "one\n"})
    folder.up()
    time.sleep(1)
    folder.down()
    message = json.dumps({"base": "one\n", "text": "one\n" + "B" * 200_000 + "\n", "session": "run"}).encode()
    command = ["bash", "-c", 'trap "" XFSZ; ulimit -f 64; exec teamtypev save --directory "$0" "$0/a.txt"',
               str(folder.path)]
    done = subprocess.run(command, input=b"Content-Length: %d\r\n\r\n%s" % (len(message), message),
                          capture_output=True, timeout=45)
    check(done.returncode != 0, "said it saved")
    check(b"not saved within" in done.stdout + done.stderr, done.stdout + done.stderr)
    folder.up()


STUB_CLIENT = """#!/usr/bin/env python3
# Answers a save and sends a patch in one write, as a client does while somebody else types.
import json, sys

def read():
    header = b""
    while not header.endswith(b"\\r\\n\\r\\n"):
        byte = sys.stdin.buffer.read(1)
        if not byte:
            sys.exit()
        header += byte
    return json.loads(sys.stdin.buffer.read(int(header.split()[1])))

def framed(message):
    body = json.dumps({"jsonrpc": "2.0", **message}).encode()
    return b"Content-Length: %d\\r\\n\\r\\n" % len(body) + body

def send(*messages):
    sys.stdout.buffer.write(b"".join(map(framed, messages)))
    sys.stdout.buffer.flush()

turn = 0
while True:
    got = read()
    method, params = got.get("method"), got.get("params", {})
    turn += method == "change"
    if method == "hello":
        send({"id": got["id"], "result": {}})
    elif method == "open":
        send({"method": "opened", "params": {"tab": params["tab"]}})
    elif method == "save":
        start = {"line": 0, "character": 0}
        delta = [{"range": {"start": start, "end": start}, "replacement": "theirs "}]
        send({"id": got["id"], "result": "success"},
             {"method": "patch", "params": {"tab": params["tab"], "turn": turn, "delta": delta}})
"""


def patch_behind_the_answer_to_a_save() -> None:
    """What comes in one piece with the answer to a save must not wait for the next message."""
    programs = WORK / "stub"
    programs.mkdir()
    _ = (programs / "teamtypev").write_text(STUB_CLIENT)
    (programs / "teamtypev").chmod(0o755)
    folder = Folder("behind", {"a.txt": "one\n"})
    emacs = Emacs("behind", programs)
    file = folder.path / "a.txt"
    emacs.open(file)
    emacs.save(file)
    until("the patch in the buffer", lambda: emacs.has(file, "theirs"), 5)


MID = "keep one\naaa two\naaa three\naaa four\nkeep five\n"


def press(emacs: Emacs, keys: str) -> None:
    """Type `keys`, which Emacs reads as it reads the keyboard's."""
    _ = emacs("(progn (setq unread-command-events (append unread-command-events "
              f'(listify-key-sequence (kbd "{keys}")))) t)')
    time.sleep(0.7)


def mid_command(name: str) -> tuple[Folder, Emacs, Path]:
    folder, emacs, file = shared(name, {"a.txt": MID})
    _ = emacs.within(file, "(progn (transient-mark-mode 1) (goto-char 1) t)")
    return folder, emacs, file


def a_line_from_another(folder: Folder, emacs: Emacs, file: Path) -> None:
    """A line above, which the buffer is not to get while the command is under way."""
    folder.outside("a.txt", lambda text: "others\n" + text)
    time.sleep(1.5)
    check("others" not in emacs.text(file), f"applied mid-command: {emacs.text(file)!r}")


def ends_as(folder: Folder, emacs: Emacs, file: Path, made: str) -> None:
    until("both changes in the file", lambda: folder.read("a.txt") == "others\n" + made, 15)
    until("both changes in the buffer", lambda: emacs.text(file) == json.dumps("others\n" + made), 15)


def a_line_of_another_waits_for_the_command(how: str) -> None:
    """A command that read positions changes the text it was meant for, though another adds a line
    above in its middle; so does one that is quit."""
    before, after, made = {
        "query-replace": ("M-% aaa RET bbb RET y", "y y", MID.replace("aaa", "bbb")),
        "query-replace-all": ("M-% aaa RET bbb RET y", "!", MID.replace("aaa", "bbb")),
        "query-replace-quit": ("M-% aaa RET bbb RET y", "C-g", MID.replace("aaa", "bbb", 1)),
        "query-replace-edit": ("M-% aaa RET bbb RET y C-r", "C-M-c !", MID.replace("aaa", "bbb")),
        "rectangle": ("C-n C-SPC C-n C-n C-f C-x r t Z", "RET", "keep one\nZaa two\nZaa three\nZaa four\nkeep five\n"),
        "rectangle-quit": ("C-n C-SPC C-n C-n C-f C-x r t Z", "C-g", MID),
    }[how]
    folder, emacs, file = mid_command(how)
    press(emacs, before)
    a_line_from_another(folder, emacs, file)
    press(emacs, after)
    ends_as(folder, emacs, file, made)


def saved_while_a_patch_waits() -> None:
    """In a recursive edit of `query-replace`: the save ends at once."""
    folder, emacs, file = mid_command("save-held")
    press(emacs, "M-% aaa RET bbb RET y C-r")
    a_line_from_another(folder, emacs, file)
    began = time.monotonic()
    press(emacs, "M-> m i n e RET C-x C-s")
    until("saved", lambda: "mine" in folder.read("a.txt") and not modified(emacs, file), 10)
    check(time.monotonic() - began < 8, "the save waited")
    check("is not saved" not in emacs.messages() and "not save" not in emacs.messages(), emacs.messages())
    check("others" not in emacs.text(file), f"applied mid-command: {emacs.text(file)!r}")
    press(emacs, "C-M-c q")
    ends_as(folder, emacs, file, MID.replace("aaa", "bbb", 1) + "mine\n")


def client_ended_while_a_patch_waits() -> None:
    """The next client sends it: it is there once. Nothing waits in another buffer meanwhile."""
    folder, emacs, file = mid_command("restart-held")
    other = folder.path / "b.txt"
    _ = other.write_text("other\n")
    emacs.open(other)
    emacs.open(file)
    pid = client_pid(emacs, file)
    press(emacs, "M-x")
    a_line_from_another(folder, emacs, file)
    folder.outside("b.txt", lambda text: "more\n" + text)
    until("the other buffer", lambda: emacs.has(other, "more"))
    os.kill(pid, signal.SIGKILL)
    until("a new client", lambda: client_pid(emacs, file) not in [0, pid])
    time.sleep(1.5)
    check("others" not in emacs.text(file), f"applied mid-command: {emacs.text(file)!r}")
    press(emacs, "C-g")
    ends_as(folder, emacs, file, MID)


CASES = [
    revert, raw_bytes_wait_until_mended, refused_resume_deletes_no_text_of_others, 
    *[lambda first=first: refused_resume_of_a_saved_buffer_takes_the_file(first) for first in ["stopped", "connected"]],
    indirect_buffer, saved_without_a_daemon, saved_while_the_daemon_is_away,
    *[lambda how=how, other=other: left(how, other)
      for how, other in [("kill", "none"), ("kill", "same"), ("kill", "rewrite"), ("quit", "none")]],
    deleted_while_the_daemon_is_away, daemon_updated, full_disk, two_emacs, crlf_and_no_utf_8, narrowed_two_windows_and_major_mode, renamed,
    auto_revert_save_and_delete, vc_revert_and_recover_file, one_mebibyte_reports_only_what_changed,
    write_protected,
    changed_without_a_hook, stopped_while_another_typed,
    *[lambda how=how: ended_by_a_signal(how) for how in [signal.SIGTERM, signal.SIGHUP]],
    a_save_that_cannot_be_stored_ends, patch_behind_the_answer_to_a_save,
    *[lambda how=how: ended_during_a_patch(how) for how in ["kill", "term"]],
]


def end_the_rest() -> None:
    """Ends what an editor of this run started and a case left stopped."""
    for process in Path("/proc").glob("[0-9]*"):
        try:
            if os.readlink(process / "cwd").startswith(f"{WORK}/"):
                os.kill(int(process.name), signal.SIGKILL)
        except OSError:
            continue


def run_case(case: Callable[[], None], name: str) -> bool:
    try:
        case()
    except Exception:
        print(f"FAILED {name}: {traceback.format_exc(limit=-3)}", flush=True)
        if os.environ.get("SESSION_LOGS"):
            for log in sorted(WORK.glob("*.log")):
                print(f"--- {log.name}: {log.read_bytes()[-1500:]!r}", flush=True)
            for journal in sorted(WORK.glob("*/.teamtypev/tabs/*")):
                print(f"--- {journal}: {journal.stat().st_size} {journal.read_bytes()[-600:]!r}", flush=True)
        return False
    return True


def run_at_home(case: Callable[[], None], name: str) -> bool:
    """`run_case` with a HOME of its own for all that the case starts, beside other cases. It ends what
    it started at once, as what piles up passes the limit on processes and threads."""
    HERE.home, HERE.started = tempfile.mkdtemp(prefix="home.", dir=WORK), []
    passed = run_case(case, name)
    for process in HERE.started:
        end(process)
    mark = f"HOME={HERE.home}".encode()
    for process in Path("/proc").glob("[0-9]*"):
        try:
            if mark in (process / "environ").read_bytes().split(b"\0"):
                os.kill(int(process.name), signal.SIGKILL)
        except OSError:
            continue
    return passed


def end_all() -> None:
    for process in STARTED:
        end(process)
    STARTED.clear()
    end_the_rest()


def run_cases(cases: list[Callable[[], None]], waiting: list[Callable[[], None]], at_once: int) -> int:
    """Runs those of `cases` and `waiting` whose names have an argument of the command line in them, or all.
    Those of `waiting`, which mostly wait, run first, `at_once` of them at a time."""
    wanted = sys.argv[1:]

    def named(these: list[Callable[[], None]]) -> list[tuple[Callable[[], None], str]]:
        both = [(case, case.__name__ if case.__name__ != "<lambda>" else
                 " ".join([*case.__code__.co_names, *map(str, case.__defaults__ or ())])) for case in these]
        return [(case, name) for case, name in both if not wanted or any(w in name for w in wanted)]

    with ThreadPoolExecutor(at_once) as pool:
        passed = list(pool.map(lambda both: run_at_home(*both), named(waiting)))
    end_all()
    for case, name in named(cases):
        passed.append(run_case(case, name))
        end_all()
    if all(passed):
        shutil.rmtree(WORK, ignore_errors=True)
        return 0
    return 1

WAITING = [
    *[lambda daemon=daemon: client_gives_up(daemon) for daemon in ["up", "down"]],
    saved_while_the_daemon_hangs, client_hangs, all_saved_while_the_daemon_hangs,
    *[lambda who=who: ended_while_saving(who) for who in ["daemon", "client"]],
    *[lambda how=how: asked_before_overwriting(how) for how in ["hung", "unreadable"]],
    *[lambda starts=starts: saved_while_the_store_is_taken(starts) for starts in [False, True]],
    an_editor_without_a_session_saves,
    *[lambda how=how: a_line_of_another_waits_for_the_command(how)
      for how in ["query-replace", "query-replace-all", "query-replace-quit", "query-replace-edit", "rectangle",
                  "rectangle-quit"]],
    saved_while_a_patch_waits,
    client_ended_while_a_patch_waits,
]


if __name__ == "__main__":
    sys.exit(run_cases(CASES, WAITING, 4))
