#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 TeamTypeV contributors
#
# SPDX-License-Identifier: AGPL-3.0-or-later
"""What people do with a file in Neovim while TeamTypeV shares it, or does not. Run by `whole_product.py`.

Each case is one thing that lost, doubled or blocked text before, or an ordinary Neovim action.
`SESSION_PLUGIN` names the folder of another Neovim plugin, to see a case fail with it.
`TEAMTYPEV_NVIM_BINARY` names another Neovim.
"""

import json
import os
import shutil
import signal
import socket
import subprocess
import time
from collections.abc import Callable
from pathlib import Path

from emacs_session import STARTED, WORK, Folder, check, end, once, resumes_after_connected, run_cases, start, stop, until

LIVE = Path(__file__).resolve().parent
NVIM = os.environ.get("TEAMTYPEV_NVIM_BINARY") or shutil.which("nvim") or "nvim"
PLUGIN = os.environ.get("SESSION_PLUGIN") or str(LIVE.parent.parent / "nvim-plugin")


class Nvim:
    def __init__(self, name: str, programs: Path | None = None) -> None:
        self.socket = WORK / f"{name}.nvim"
        self.log = WORK / f"{name}.log"
        self.code = WORK / f"{name}.lua"
        env = dict(os.environ, NVIM_LOG_FILE=str(WORK / f"{name}.nvimlog"))
        if programs:
            env["PATH"] = f"{programs}:{env['PATH']}"
            # The plugin takes this one before what is on the path.
            env["TEAMTYPEV_BINARY"] = str(programs / "teamtypev")
        self.process = start([NVIM, "--headless", "--clean", "-n", "--listen", str(self.socket), "--cmd",
                              f"set runtimepath^={PLUGIN}"], self.log, WORK, env)
        until("Neovim", self.socket.exists)
        time.sleep(0.2)

    def remote(self, how: str, what: str, limit_s: float = 30) -> str:
        done = subprocess.run([NVIM, "--server", str(self.socket), how, what], capture_output=True, text=True,
                              timeout=limit_s)
        assert done.returncode == 0, f"{what}: {done.stdout}{done.stderr}"
        # 0.9 prints the result to stderr.
        return done.stdout or done.stderr

    def lua(self, code: str, limit_s: float = 30) -> str:
        _ = self.code.write_text(code)
        return self.remote("--remote-expr", f"""luaeval("tostring((dofile(_A)))", "{self.code}")""", limit_s).strip("\n")

    def keys(self, keys: str) -> None:
        _ = self.remote("--remote-send", keys)

    def command(self, command: str, limit_s: float = 30) -> str:
        """The error of the command, or nothing."""
        return self.lua(f"local ok, err = pcall(vim.cmd, {lua_string(command)}) return ok and '' or err", limit_s)

    def open(self, file: Path, shared: bool = True) -> None:
        _ = self.lua(f"vim.cmd.edit(vim.fn.fnameescape({lua_string(str(file))})) return ''")
        if shared:
            self.until_shared(file)
        else:
            time.sleep(1)

    def buffer(self, file: Path) -> str:
        return f"vim.fn.bufnr({lua_string(str(file))})"

    def shared(self, file: Path) -> bool:
        return self.lua(f"return vim.b[{self.buffer(file)}].teamtypev") == "true"

    def until_shared(self, file: Path) -> None:
        until(f"sharing of {file.name}", lambda: self.shared(file))

    def modified(self, file: Path) -> bool:
        return self.lua(f"return vim.bo[{self.buffer(file)}].modified") == "true"

    def type(self, file: Path, text: str, row: int = -1) -> None:
        """A new line with `text`, before line `row`."""
        _ = self.lua(f"vim.api.nvim_buf_set_lines({self.buffer(file)}, {row}, {row}, true, {{{lua_string(text)}}}) return ''")

    def text(self, file: Path) -> str:
        return json.loads(self.lua(f"local b = {self.buffer(file)} local t = table.concat("
                                   "vim.api.nvim_buf_get_lines(b, 0, -1, true), '\\n') "
                                   "return vim.json.encode(vim.bo[b].eol and t .. '\\n' or t)"))

    def has(self, file: Path, text: str) -> bool:
        return text in self.text(file)

    def messages(self) -> str:
        return self.lua("return vim.fn.execute('messages')")

    def gone(self) -> bool:
        return self.process.poll() is not None


def lua_string(text: str) -> str:
    return "[==[\n" + text + "]==]"


def both_ways(folder: Folder, nvim: Nvim, name: str, mark: str) -> None:
    """The buffer is still shared: what it gets and what it gives arrive."""
    file = folder.path / name
    nvim.type(file, f"mine{mark}")
    until(f"mine{mark} on disk", lambda: f"mine{mark}" in folder.read(name))
    folder.outside(name, lambda text: text + f"theirs{mark}\n")
    until(f"theirs{mark} in the buffer", lambda: nvim.has(file, f"theirs{mark}"))


def shared(name: str, files: dict[str, str], programs: Path | None = None) -> tuple[Folder, Nvim, Path]:
    folder = Folder(name, files)
    folder.up()
    nvim = Nvim(name, programs)
    file = folder.path / next(iter(files))
    nvim.open(file)
    return folder, nvim, file


def agrees(folder: Folder, nvim: Nvim, name: str) -> None:
    file = folder.path / name
    until(f"{name} on disk as in Neovim", lambda: nvim.text(file) == folder.read(name))


def write_and_quit(command: str) -> None:
    folder, nvim, file = shared(f"quit{len(command)}{command[0]}", {"a.txt": "hello\n"})
    nvim.type(file, "typed")
    check(nvim.modified(file), "not modified after typing")
    nvim.keys(f":{command}<CR>")
    until(f"the end after :{command}", nvim.gone)
    once(folder.read("a.txt"), "hello", "typed")


def write() -> None:
    folder, nvim, file = shared("write", {"a.txt": "hello\n", "b.txt": "b\n"})
    nvim.type(file, "typed")
    check(nvim.command("write") == "", nvim.messages())
    check(not nvim.modified(file), "modified after :w")
    other = folder.path / "b.txt"
    nvim.open(other)
    nvim.type(other, "b typed")
    nvim.type(file, "typed again")
    check(nvim.command("wall") == "", nvim.messages())
    check(not nvim.modified(file) and not nvim.modified(other), "modified after :wa")
    once(folder.read("a.txt"), "typed again")
    once(folder.read("b.txt"), "b typed")
    both_ways(folder, nvim, "a.txt", "1")
    nvim.open(file)
    check(nvim.command("write") == "", nvim.messages())
    folder.outside("a.txt", lambda text: text + "after the save\n")
    until("others' text", lambda: nvim.has(file, "after the save"))
    check(not nvim.modified(file), "others' text makes the buffer modified")
    _ = nvim.lua("""vim.api.nvim_create_autocmd('FileChangedShell', {callback = function()
        vim.g.choice = vim.v.fcs_choice end}) return ''""")
    # As a typed command: a script's `:checktime` waits.
    nvim.keys(":checktime<CR>")
    until("the check of the file", lambda: nvim.lua("return vim.g.choice") != "nil")
    check(nvim.lua("return vim.g.choice") == "", "Neovim asks about the daemon's writes")
    nvim.keys(":q<CR>")
    until("the end after :q", nvim.gone)


def write_autocommands() -> None:
    folder, nvim, file = shared("autocommands", {"a.txt": "hello\n"})
    _ = nvim.lua("""vim.g.seen = ''
        vim.api.nvim_create_autocmd('BufWritePre', {callback = function()
            vim.api.nvim_buf_set_lines(0, 0, 0, true, {'formatted'})
            vim.g.seen = vim.g.seen .. 'pre ' end})
        vim.api.nvim_create_autocmd('BufWritePost', {callback = function() vim.g.seen = vim.g.seen .. 'post' end})""")
    check(nvim.command("write") == "", nvim.messages())
    check(nvim.lua("return vim.g.seen") == "pre post", nvim.lua("return vim.g.seen"))
    once(folder.read("a.txt"), "formatted")


def write_elsewhere_and_rename() -> None:
    folder, nvim, file = shared("rename", {"a.txt": "hello\n"})
    check(nvim.command(f"write {folder.path}/copy.txt") == "", nvim.messages())
    once(folder.read("copy.txt"), "hello")
    nvim.type(file, "typed")
    check(nvim.command(f"saveas {folder.path}/new.txt") == "", nvim.messages())
    nvim.until_shared(folder.path / "new.txt")
    both_ways(folder, nvim, "new.txt", "1")
    once(folder.read("a.txt"), "typed")
    check("theirs1" not in folder.read("a.txt"), "the old file follows")
    check(nvim.command(f"file {folder.path}/moved.txt") == "", nvim.messages())
    nvim.until_shared(folder.path / "moved.txt")
    both_ways(folder, nvim, "moved.txt", "2")


def reload() -> None:
    folder, nvim, file = shared("reload", {"a.txt": "hello\n"})
    for i, command in enumerate(["edit!", "edit", "edit!"]):
        agrees(folder, nvim, "a.txt")
        _ = nvim.command("write")
        check(nvim.command(command) == "", nvim.messages())
        nvim.until_shared(file)
        both_ways(folder, nvim, "a.txt", str(i))
    once(folder.read("a.txt"), "hello", "mine0", "theirs0", "mine2")


def closed_and_reopened() -> None:
    folder, nvim, file = shared("closed", {"a.txt": "hello\n"})
    nvim.type(file, "typed")
    check(nvim.command("bdelete!") == "", nvim.messages())
    time.sleep(0.5)
    folder.outside("a.txt", lambda text: text + "meanwhile\n")
    time.sleep(0.5)
    nvim.open(file)
    both_ways(folder, nvim, "a.txt", "1")
    once(folder.read("a.txt"), "typed", "meanwhile", "hello")


def saved_without_a_daemon() -> None:
    folder = Folder("nodaemon", {"a.txt": "hello\n", ".env": "SECRET=1\n", ".gitignore": ".env\n"})
    nvim = Nvim("nodaemon")
    for name in ["a.txt", ".env"]:
        file = folder.path / name
        nvim.open(file, shared=False)
        nvim.type(file, "typed")
        time.sleep(0.5)
        check(nvim.command("write") == "", nvim.messages())
        check("typed" in folder.read(name), f"{name} was not saved: {folder.read(name)!r}")
    check("SECRET" not in folder.journals(), "an ignored file is in a journal")
    folder.up()
    time.sleep(1.5)
    file = folder.path / ".env"
    nvim.type(file, "more")
    check(nvim.command("write") == "", nvim.messages())
    check("more" in folder.read(".env"), "an ignored file cannot be saved with a daemon")
    check("SECRET" not in folder.journals(), "an ignored file is in a journal")
    nvim.until_shared(folder.path / "a.txt")
    once(folder.read("a.txt"), "typed", "hello")


def typed_before_the_daemon() -> None:
    folder = Folder("before", {"a.txt": "hello\n"})
    nvim = Nvim("before")
    file = folder.path / "a.txt"
    nvim.open(file, shared=False)
    nvim.type(file, "typed before")
    folder.up()
    nvim.until_shared(file)
    until("what was typed", lambda: "typed before" in folder.read("a.txt"))
    both_ways(folder, nvim, "a.txt", "1")
    once(folder.read("a.txt"), "typed before", "hello")
    # Typed before the plugin looked at the buffer, as when it is loaded late.
    other = folder.path / "b.txt"
    _ = other.write_text("b\n")
    _ = nvim.lua("require('teamtypev').enable('teamtypev', false) return ''")
    nvim.open(other, shared=False)
    nvim.type(other, "typed early")
    _ = nvim.lua("require('teamtypev').enable('teamtypev') vim.cmd('doautocmd BufRead') return ''")
    nvim.until_shared(other)
    until("what was typed early", lambda: "typed early" in folder.read("b.txt"))
    once(folder.read("b.txt"), "typed early", "b\n")


def saved_while_the_daemon_is_away() -> None:
    folder, nvim, file = shared("away", {"a.txt": "alpha\nbeta\n"})
    folder.down()
    nvim.type(file, "typed while away")
    time.sleep(0.5)
    check(nvim.command("write") == "", nvim.messages())
    check("typed while away" in folder.read("a.txt"), f"not saved: {folder.read('a.txt')!r} {nvim.messages()}")
    nvim.type(file, "and again")
    check(nvim.command("write") == "", nvim.messages())
    for i in range(5):
        nvim.type(file, f"more{i}")
        check(nvim.command("write") == "", nvim.messages())
    check("is not saved" not in nvim.messages(), f"a save failed: {nvim.messages()}")
    folder.up()
    nvim.until_shared(file)
    both_ways(folder, nvim, "a.txt", "1")
    once(folder.read("a.txt"), "typed while away", "and again", "alpha", *[f"more{i}" for i in range(5)])


def killed_daemon() -> None:
    folder, nvim, file = shared("killed", {"a.txt": "alpha\n"})
    for i in range(6):
        for j in range(10):
            nvim.type(file, f"w{i}.{j};")
        folder.down()
        nvim.type(file, f"away{i};")
        folder.up()
    agrees(folder, nvim, "a.txt")
    once(folder.read("a.txt"), "alpha", *[f"w{i}.{j};" for i in range(6) for j in range(10)],
         *[f"away{i};" for i in range(6)])


def client_pid_or_none(nvim: Nvim) -> int | None:
    try:
        return client_pid(nvim)
    except AssertionError:
        return None


def client_pid(nvim: Nvim) -> int:
    """The program that the Neovim started."""
    for task in Path("/proc").glob("[0-9]*"):
        try:
            parent = int(task.joinpath("stat").read_text().rsplit(")", 1)[1].split()[1])
            command = task.joinpath("cmdline").read_bytes().split(b"\0")
        except OSError:
            continue
        if parent == nvim.process.pid and b"--session" in command:
            return int(task.name)
    raise AssertionError("no client")


def killed_client() -> None:
    folder, nvim, file = shared("client", {"a.txt": "alpha\n"})
    for i in range(3):
        nvim.type(file, f"w{i};")
        os.kill(client_pid(nvim), signal.SIGKILL)
        nvim.type(file, f"after{i};")
        time.sleep(1)
    nvim.until_shared(file)
    both_ways(folder, nvim, "a.txt", "1")
    once(folder.read("a.txt"), "alpha", *[f"w{i};" for i in range(3)], *[f"after{i};" for i in range(3)])
    check("offline" not in nvim.messages(), f"said offline with a daemon there: {nvim.messages()}")


def client_gives_up(daemon: str, command: str) -> None:
    """A client that keeps ending: only the user's own typing reached the file, so nothing is asked, and no
    later Neovim says that the file lacks what it has."""
    name = f"gives-up-{daemon}"
    folder, nvim, file = shared(name, {"a.txt": "alpha\n"})
    nvim.type(file, "first")
    until("first on disk", lambda: "first" in folder.read("a.txt"))
    if daemon == "down":
        folder.down()
    nvim.type(file, "typed")
    time.sleep(0.5)
    pid = 0
    for _ in range(4):
        until("a new client", lambda: client_pid_or_none(nvim) not in [None, pid])
        pid = client_pid(nvim)
        os.kill(pid, signal.SIGKILL)
    until("given up", lambda: "keeps ending" in nvim.messages())
    check(nvim.lua("return require('teamtypev').status()") == "TeamTypeV: not shared",
          nvim.lua("return require('teamtypev').status()"))
    nvim.type(file, "late")
    nvim.keys(f":{command}<CR>")
    time.sleep(1)
    asked = "changed on disk" in nvim.messages()
    check(not asked, f"asked: {nvim.messages()}")
    check(not nvim.modified(file), "not saved")
    nvim.keys(":q<CR>")
    until("the end", nvim.gone)
    if daemon == "down":
        folder.up()
    later = Nvim(f"{name}-later")
    later.open(folder.path / "a.txt", shared=False)
    time.sleep(4)
    check("put into" not in later.messages(), later.messages())
    once(folder.read("a.txt"), "alpha", "first", "typed", "late")


def others_text_is_asked_about() -> None:
    """After a client gave up, what another program wrote is not overwritten unasked."""
    folder, nvim, file = shared("others", {"a.txt": "alpha\n"})
    nvim.keys("ggOfirst<Esc>")
    time.sleep(1)
    nvim.keys("ggOsecond<Esc>")
    time.sleep(1)
    pid = 0
    for _ in range(4):
        until("a new client", lambda: client_pid_or_none(nvim) not in [None, pid])
        pid = client_pid(nvim)
        os.kill(pid, signal.SIGKILL)
    until("given up", lambda: "keeps ending" in nvim.messages())
    # Another removes a line again: the file then holds what was typed before the newest text.
    folder.outside("a.txt", lambda text: text.replace("second\n", ""))
    nvim.type(file, "typed")
    nvim.keys(":write<CR>")
    time.sleep(1)
    nvim.keys("n")
    time.sleep(0.5)
    check("changed on disk" in nvim.messages(), f"not asked: {nvim.messages()}")
    check("second" not in folder.read("a.txt") and nvim.modified(file), folder.read("a.txt"))


def a_line_of_another_waits_for_the_command() -> None:
    """A command that remembers a line number changes the lines it was meant for, though another adds
    a line above in its middle."""
    text = "keep one\naaa two\naaa three\naaa four\nkeep five\n"
    commands = [  # the keys before and after the other's line, and what they make of the text
        ("block", "2G0<C-v>jjIZ", "<Esc>", "keep one\nZaaa two\nZaaa three\nZaaa four\nkeep five\n"),
        ("confirm", ":%s/aaa/bbb/gc<CR>y", "yy", "keep one\nbbb two\nbbb three\nbbb four\nkeep five\n"),
        ("operator", "3Gd", "d", "keep one\naaa two\naaa four\nkeep five\n"),
        ("range", ":2,3", "d<CR>", "keep one\naaa four\nkeep five\n"),
        ("completion", "Goaaa<C-x><C-l>", "<C-e><Esc>", text + "aaa\n"),
        ("visual-block", "2G0<C-v>jj", "rZ", "keep one\nZaa two\nZaa three\nZaa four\nkeep five\n"),
        ("visual-block-up", "4G0<C-v>kk", "d", "keep one\naa two\naa three\naa four\nkeep five\n"),
        ("visual-lines", "2GVj", "d", "keep one\naaa four\nkeep five\n"),
        ("select", "2Ggh", "Z<Esc>", "keep one\nZaa two\naaa three\naaa four\nkeep five\n"),
    ]
    folder, nvim, _ = shared("mid", {name: text for name, *_ in commands})
    for name, before, after, made in commands:
        file = folder.path / name
        nvim.open(file)
        nvim.keys("gg0")
        nvim.keys(before)
        time.sleep(0.5)
        folder.outside(name, lambda old: "others\n" + old)
        time.sleep(1.5)
        nvim.keys(after)
        until(f"{name}: both changes", lambda: folder.read(name) == "others\n" + made)
        agrees(folder, nvim, name)


def only_lines_below_a_selection_come_at_once() -> None:
    """With the cursor at either end, what another adds below both ends is shown, what changes the lines
    between them waits."""
    for name, select in [("cursor-below", "2GVj"), ("cursor-above", "3GVk")]:
        folder, nvim, file = shared(name, {"a.txt": "one\ntwo\nthree\nfour\n"})
        nvim.keys(select)
        time.sleep(0.5)
        folder.outside("a.txt", lambda old: old + "below\n")
        until(f"{name}: the line below", lambda: "below" in nvim.text(file))
        folder.outside("a.txt", lambda old: old.replace("three", "between\nthree"))
        time.sleep(1.5)
        check("between" not in nvim.text(file), f"{name}: applied in the selection: {nvim.text(file)!r}")
        nvim.keys("<Esc>")
        until(f"{name}: the line between", lambda: "between" in nvim.text(file))
        agrees(folder, nvim, "a.txt")


def client_ended_while_a_patch_waits() -> None:
    """The next client sends it: it is there once."""
    folder, nvim, file = shared("held", {"a.txt": "alpha\n"})
    pid = client_pid(nvim)
    nvim.keys(":")
    folder.outside("a.txt", lambda old: "others\n" + old)
    time.sleep(1.5)
    check("others" not in nvim.text(file), f"applied mid-command: {nvim.text(file)!r}")
    os.kill(pid, signal.SIGKILL)
    until("a new client", lambda: client_pid_or_none(nvim) not in [None, pid])
    time.sleep(1.5)
    nvim.keys("<Esc>")
    until("the line", lambda: "others" in nvim.text(file))
    time.sleep(1)
    check(nvim.text(file) == folder.read("a.txt") == "others\nalpha\n", f"{nvim.text(file)!r}")


def others_text_leaves_no_mark_inside_a_character() -> None:
    """Another replaces what a mark is in, and where `gi` goes, which the user then goes to."""
    for name, before, after, made in [
        ("mark", "0llma0", "0d`a", "\U0001f49ad\n"),
        ("gi", "0lli<Esc>0", "giZ<Esc>", "aZ\U0001f49ad\n"),
    ]:
        folder, nvim, file = shared(name, {"a.txt": "abcd\n"})
        nvim.keys(before)
        time.sleep(0.5)
        folder.outside("a.txt", lambda _: "a\U0001f49ad\n")
        until("the character", lambda: "\U0001f49a" in nvim.text(file))
        nvim.keys(after)
        until(f"{name}: a whole character", lambda: folder.read("a.txt") == made)
        agrees(folder, nvim, "a.txt")
        check("not UTF-8" not in nvim.messages(), nvim.messages())


def bytes_that_are_not_utf_8_wait_until_mended() -> None:
    """The client cannot read them: the buffer says so and stays shared."""
    folder, nvim, file = shared("unmended", {"a.txt": "alpha\n"})
    pid = client_pid(nvim)
    buffer = nvim.buffer(file)
    _ = nvim.lua(f"vim.api.nvim_buf_set_lines({buffer}, 0, 0, true, {{'half \\240\\159\\146'}}) return ''")
    until("the warning", lambda: "line 1 holds bytes that are not UTF-8" in nvim.messages())
    folder.outside("a.txt", lambda old: old + "theirs\n")
    time.sleep(1.5)
    nvim.command("write")
    check(folder.read("a.txt") == "alpha\ntheirs\n", folder.read("a.txt"))
    _ = nvim.lua(f"vim.api.nvim_buf_set_lines({buffer}, 0, 1, true, {{'mended'}}) return ''")
    until("both changes", lambda: folder.read("a.txt") == "mended\nalpha\ntheirs\n")
    agrees(folder, nvim, "a.txt")
    check(client_pid(nvim) == pid and "keeps ending" not in nvim.messages(), nvim.messages())


def refused_resume_deletes_no_text_of_others() -> None:
    """The client, which did not get what others typed, is killed and its journal is gone: the buffer
    is not shared again by itself."""
    folder, nvim, file = shared("refused", {"a.txt": "alpha\n"})
    pid = client_pid(nvim)
    stop(pid)
    folder.outside("a.txt", lambda old: old + "theirs\n")
    nvim.type(file, "mine")
    time.sleep(1)
    for journal in (folder.path / ".teamtypev/tabs").glob("*"):
        journal.unlink()
    os.kill(pid, signal.SIGKILL)
    until("the warning", lambda: "is no longer shared" in nvim.messages())
    time.sleep(3)
    check(folder.read("a.txt") == "alpha\ntheirs\n", folder.read("a.txt"))
    check(nvim.has(file, "mine") and not nvim.shared(file), nvim.text(file))
    check(":e! takes it" in nvim.messages(), nvim.messages())


def refused_resume_shares_again(first: str) -> None:
    """The file has the buffer's text, so the buffer is shared anew by itself, whether the next client
    says `first` that the resume is refused or that it is connected."""
    folder = Folder(f"again-{first}", {"a.txt": "alpha\n"})
    folder.up()
    nvim = Nvim(f"again-{first}", resumes_after_connected(first) if first == "connected" else None)
    file = folder.path / "a.txt"
    nvim.open(file)
    # A buffer that never reported anything is resumed all the same.
    nvim.type(file, "mine")
    check(nvim.command("write") == "", nvim.messages())
    pid = client_pid(nvim)
    for journal in (folder.path / ".teamtypev/tabs").glob("*"):
        journal.unlink()
    if first == "stopped":
        folder.down()
    os.kill(pid, signal.SIGKILL)
    until("the warning", lambda: "is no longer shared" in nvim.messages())
    if first == "stopped":
        folder.up()
    until("shared again", lambda: nvim.shared(file))
    both_ways(folder, nvim, "a.txt", "1")


def broken_buffer_deletes_no_text_of_others(ends: str) -> None:
    """The client or the daemon is killed while the buffer lacks what others typed, and cannot be read."""
    folder, nvim, file = shared(f"unmended-{ends}", {"a.txt": "alpha\n"})
    buffer = nvim.buffer(file)
    _ = nvim.lua(f"vim.api.nvim_buf_set_lines({buffer}, 0, 0, true, {{'half \\240\\159\\146'}}) return ''")
    until("the warning", lambda: "bytes that are not UTF-8" in nvim.messages())
    folder.outside("a.txt", lambda old: old + "theirs\n")
    time.sleep(1)
    if ends == "client":
        pid = client_pid(nvim)
        os.kill(pid, signal.SIGKILL)
        until("another client", lambda: client_pid_or_none(nvim) not in (None, pid))
    else:
        folder.down()
        folder.up()
    time.sleep(2)
    nvim.keys("u")
    until("theirs in the buffer", lambda: "theirs" in nvim.text(file), 20)
    nvim.command("write")
    check(folder.read("a.txt") == "alpha\ntheirs\n", folder.read("a.txt"))
    agrees(folder, nvim, "a.txt")


def others_text_around_the_cursor_splits_no_character() -> None:
    """Another replaces what is under the cursor of a user in insert mode, who then types on."""
    folder, nvim, file = shared("split", {"a.txt": "abcd\n"})
    nvim.keys("gg0lli")
    time.sleep(0.5)
    folder.outside("a.txt", lambda _: "a\U0001f49ad\n")
    until("the character", lambda: "\U0001f49a" in nvim.text(file))
    nvim.keys("Z<Esc>")
    until("what is typed", lambda: "Z" in folder.read("a.txt"))
    agrees(folder, nvim, "a.txt")
    check("\U0001f49a" in folder.read("a.txt"), folder.read("a.txt"))
    check("keeps ending" not in nvim.messages(), nvim.messages())


def an_unused_menu_does_not_hide_others_text() -> None:
    """A menu that opened while the user types, with nothing chosen, is closed after a while. What the
    user typed just then comes after it, as typed."""
    folder, nvim, file = shared("menu", {"a.txt": "alpha\n"})
    _ = nvim.lua("vim.o.completeopt = 'menu,menuone,noselect' local feed = vim.api.nvim_feedkeys "
                 "vim.api.nvim_feedkeys = function(keys, ...) feed('bb', 't', false) feed(keys, ...) end return ''")
    nvim.keys("Goaa<Cmd>call complete(1, ['aaa', 'aab'])<CR>")
    time.sleep(0.5)
    folder.outside("a.txt", lambda old: "others\n" + old)
    began = time.monotonic()
    until("the line", lambda: "others" in nvim.text(file))
    check(time.monotonic() - began < 4, "waited too long")
    time.sleep(0.5)
    nvim.keys("<Esc>")
    until("both", lambda: folder.read("a.txt") == "others\nalpha\naabb\n")
    agrees(folder, nvim, "a.txt")


def typed_once(folder: Folder, nvim: Nvim) -> None:
    """In the file, in the buffer and in another editor, also once all has settled."""
    file = folder.path / "a.txt"
    second = Nvim(f"second-{folder.path.name}")
    second.open(file)
    time.sleep(3)
    for text in [folder.read("a.txt"), nvim.text(file), second.text(file)]:
        once(text, "alpha", "typed")


def daemon_hangs() -> None:
    """The save fails and nothing is written beside the daemon, which gets the text when it goes on."""
    folder, nvim, file = shared("hung", {"a.txt": "alpha\n"})
    assert folder.daemon
    stop(folder.daemon.pid)
    nvim.type(file, "typed")
    folder.outside("a.txt", lambda text: text + "another's\n")
    told = ""
    for limit_s in [22, 6]:
        began = time.monotonic()
        told += nvim.command("write", 40)
        check(time.monotonic() - began < limit_s, f"waited more than {limit_s} s")
        check(nvim.modified(file), "claims to be saved")
    check("What you typed is kept. :w! writes the file anyway" in told, told)
    check("changed on disk" not in told, told)
    check(folder.read("a.txt") == "alpha\nanother's\n", folder.read("a.txt"))
    os.kill(folder.daemon.pid, signal.SIGCONT)
    time.sleep(2)
    check(nvim.command("write") == "" and not nvim.modified(file), nvim.messages())
    typed_once(folder, nvim)
    once(folder.read("a.txt"), "another's")


def client_hangs() -> None:
    folder, nvim, file = shared("stuck", {"a.txt": "alpha\n"})
    pid = client_pid(nvim)
    stop(pid)
    nvim.type(file, "typed")
    _ = nvim.command("write", 40)
    check(not nvim.modified(file), f"not saved: {nvim.messages()}")
    check(client_pid(nvim) != pid, "the client was not replaced")
    typed_once(folder, nvim)


def ended_while_saving(who: str) -> None:
    """The one that the save waits for is killed: the save ends well all the same."""
    folder, nvim, file = shared(f"ended-{who}", {"a.txt": "alpha\n"})
    assert folder.daemon
    pid = folder.daemon.pid if who == "daemon" else client_pid(nvim)
    stop(pid)
    nvim.type(file, "typed")
    nvim.keys(":write<CR>")
    time.sleep(1)
    if who == "daemon":
        folder.down()
        folder.up()
    else:
        os.kill(pid, signal.SIGKILL)
    until("saved", lambda: not nvim.modified(file), 30)
    check("not saved" not in nvim.messages(), nvim.messages())
    typed_once(folder, nvim)


def quit_with_a_hung_daemon() -> None:
    """`:wqa` waits once, not for each file, and `:w!` is the way out. (Neovim does not tell a plugin of
    the `!` of `:wqa!`.)"""
    names = ["a.txt", "b.txt", "c.txt"]
    folder, nvim, _ = shared("wqa-hung", {name: "alpha\n" for name in names})
    assert folder.daemon
    check(nvim.command("set hidden") == "", nvim.messages())
    for name in names:
        nvim.open(folder.path / name)
    stop(folder.daemon.pid)
    for name in names:
        nvim.type(folder.path / name, "typed")
    began = time.monotonic()
    nvim.keys(":wqa<CR>")
    until("all tried", lambda: nvim.messages().count("is not saved") == 3, 40)
    check(time.monotonic() - began < 25, "waited for each file")
    check(all(nvim.modified(folder.path / name) for name in names), "claims to be saved")
    nvim.keys("<CR>")
    for name in names:
        nvim.open(folder.path / name, shared=False)
        _ = nvim.command("write!", 40)
    nvim.keys(":qa<CR>")
    until("the end", nvim.gone, 30)
    for name in names:
        once(folder.read(name), "alpha", "typed")
    os.kill(folder.daemon.pid, signal.SIGCONT)


def no_usable_store() -> None:
    """Neither a daemon nor the saved data: only `:w!` writes."""
    folder, nvim, file = shared("broken", {"a.txt": "alpha\n"})
    folder.down()
    for part in (folder.path / ".teamtypev/doc").glob("store*"):
        part.unlink()
    nvim.type(file, "typed")
    told = nvim.command("write", 40)
    check(nvim.modified(file) and folder.read("a.txt") == "alpha\n", folder.read("a.txt"))
    check(":w! writes the file anyway" in told, told)
    check(nvim.command("write!", 40) == "" and not nvim.modified(file), nvim.messages())
    once(folder.read("a.txt"), "alpha", "typed")
    until("journal without what is saved", lambda: "typed" not in folder.journals())
    nvim.type(file, "more")
    check(nvim.command("write") == "" and not nvim.modified(file), nvim.messages())
    once(folder.read("a.txt"), "alpha", "typed", "more")


def interrupted_save() -> None:
    folder, nvim, file = shared("interrupted", {"a.txt": "alpha\n"})
    pid = client_pid(nvim)
    stop(pid)
    nvim.type(file, "typed")
    nvim.keys(":write<CR>")
    time.sleep(1)
    nvim.keys("<C-c>")
    time.sleep(0.5)
    check(nvim.modified(file), "claims to be saved")
    check("not saved" in nvim.messages(), f"not told: {nvim.messages()}")
    os.kill(pid, signal.SIGCONT)


def left(how: str, other: str) -> None:
    """Neovim ends with text that no daemon has."""
    name = f"left-{how}-{other}"
    folder, nvim, file = shared(name, {"a.txt": "alpha\nbeta\n", "b.txt": "b\n"})
    folder.down()
    nvim.type(file, "IMPORTANT")
    time.sleep(0.5)
    if how == "quit":
        nvim.keys(":qa!<CR>")
    else:
        os.kill(nvim.process.pid, {"kill": signal.SIGKILL, "term": signal.SIGTERM, "hup": signal.SIGHUP}[how])
    until("the end", nvim.gone)
    time.sleep(3)
    if other == "same":
        folder.outside("a.txt", lambda text: text + "IMPORTANT\n")
    elif other == "rewrite":
        _ = (folder.path / "a.txt").write_text("another branch\n")
    folder.up()
    next_nvim = Nvim(f"{name}-next")
    next_nvim.open(folder.path / "b.txt")
    time.sleep(3)
    text = folder.read("a.txt")
    kept = "".join(f.read_text() for f in folder.path.glob(".teamtypev/trash/**/*") if f.is_file())
    if how == "quit":
        check(("IMPORTANT" in text) == (other == "same"), f"a quit without saving: {text!r}")
    elif other == "rewrite":
        check(text == "another branch\n", f"old text went into a replaced file: {text!r}")
        check("IMPORTANT" in kept, f"the text is lost: {kept!r}")
        warned = next_nvim.messages()
        check("was not put into" in warned and "\n  IMPORTANT" in warned, f"not told: {warned}")
    else:
        once(text, "IMPORTANT", "alpha")
    check("IMPORTANT" not in folder.journals(), "the journal stays")


def cut_during_a_patch(how: str) -> None:
    """Applying another's patch ends in an error, or Neovim quits, once its text is in the buffer."""
    folder, victim, file = shared(f"patch-{how}", {"a.txt": "seed\n"})
    other = Nvim(f"patch-{how}-b")
    other.open(file)
    cut = {"error": "error('fails')", "quit": "vim.cmd('qa!')"}[how]
    _ = victim.lua(f"""local c = require('teamtypev.changetracker') local apply = c.apply_delta
        c.apply_delta = function(...) c.apply_delta = apply assert(apply(...)) {cut} end return ''""")
    _ = other.lua("vim.api.nvim_buf_set_lines(0, -1, -1, true, {'theirs'}) return ''")
    if how == "quit":
        _ = victim.process.wait(20)
    # Whatever the cut editor reported is through once something typed after it is on disk.
    time.sleep(1)
    _ = other.lua("vim.api.nvim_buf_set_lines(0, -1, -1, true, {'after'}) return ''")
    until("typed after", lambda: "after" in folder.read("a.txt"))
    time.sleep(1)
    once(folder.read("a.txt"), "theirs")


def two_neovims() -> None:
    folder, first, file = shared("two", {"a.txt": "one\ntwo\n"})
    second = Nvim("two-b")
    second.open(file)
    first.type(file, "first", 0)
    second.type(file, "second")
    until("both", lambda: first.has(file, "second") and second.has(file, "first"))
    folder.down()
    first.type(file, "first away", 1)
    second.type(file, "second away")
    folder.up()
    until("agreement", lambda: first.text(file) == second.text(file) == folder.read("a.txt"))
    once(folder.read("a.txt"), "one", "two", "first away", "second away", "first\n", "second\n")


def text_as_it_is(name: str, content: str, typed_at: int = 0) -> None:
    """Line ends, a missing last one, a byte order mark: the file keeps them."""
    folder, nvim, file = shared(f"text-{name}", {"a.txt": content})
    check((folder.path / "a.txt").read_bytes().decode() == content, "changed by opening it")
    crlf = "\r\n" if "\r\n" in content else "\n"
    bom = "\ufeff" if content.startswith("\ufeff") else ""
    body = content.removeprefix(bom)
    nvim.type(file, "typed é", typed_at)
    until("typed", lambda: folder.read("a.txt") == f"{bom}typed é{crlf}{body}")
    check(nvim.command("write") == "", nvim.messages())
    check(folder.read("a.txt") == f"{bom}typed é{crlf}{body}", f"after :w: {folder.read('a.txt')!r}")
    _ = (folder.path / "a.txt").write_bytes(f"{bom}0{folder.read('a.txt').removeprefix(bom)}".encode())
    until("others' text", lambda: nvim.has(file, "0typed é"))
    nvim.type(file, "more", 0)
    until("more", lambda: folder.read("a.txt") == f"{bom}more{crlf}0typed é{crlf}{body}")


def not_utf_8() -> None:
    folder = Folder("latin1", {})
    _ = (folder.path / "a.txt").write_bytes(b"caf\xe9\n")
    folder.up()
    nvim = Nvim("latin1")
    file = folder.path / "a.txt"
    nvim.open(file, shared=False)
    check(not nvim.shared(file), "shared")
    nvim.type(file, "typed")
    check(nvim.command("write") == "", nvim.messages())
    check((folder.path / "a.txt").read_bytes() == b"caf\xe9\ntyped\n", "not written as Neovim does")
    _ = (folder.path / "b.txt").write_bytes("caf\u00e9\n".encode())
    _ = (folder.path / "mac.txt").write_bytes(b"one\rtwo\r")
    for name, option in [("b.txt", "++enc=latin1"), ("mac.txt", "++ff=mac")]:
        check(nvim.command(f"edit {option} {folder.path}/{name}") == "", nvim.messages())
        until(f"why {name} is not shared", lambda: f"{name} is not shared" in nvim.messages())
        time.sleep(2)
        check(nvim.lua("return vim.b.teamtypev") == "nil", f"{name} is shared")


def new_and_empty_files() -> None:
    folder = Folder("new", {"empty.txt": ""})
    folder.up()
    nvim = Nvim("new")
    for name in ["new.txt", "empty.txt"]:
        file = folder.path / name
        nvim.open(file)
        nvim.keys("ityped<Esc>")
        until("typed", lambda: folder.read(name) == "typed")
        check(nvim.command("write") == "", nvim.messages())
        check("changed" not in nvim.messages(), f"asked: {nvim.messages()}")


def read_only() -> None:
    folder, nvim, file = shared("readonly", {"a.txt": "alpha\n"})
    for option in ["readonly", "nomodifiable"]:
        check(nvim.command(f"setlocal {option}") == "", nvim.messages())
        folder.outside("a.txt", lambda text: text + f"theirs {option}\n")
        until(f"others' text in a {option} buffer", lambda: nvim.has(file, f"theirs {option}"))
    check("W10" not in nvim.messages(), "others' text makes Neovim warn and wait")
    check(nvim.command("setlocal modifiable") == "", nvim.messages())
    told = nvim.command("write")
    check("E45" in told, f"a readonly buffer is written: {told}")
    check(nvim.command("write!") == "", nvim.messages())


def huge() -> None:
    """Also: catching up after a long time away."""
    folder, nvim, file = shared("huge", {"a.txt": "".join(f"line {i}\n" for i in range(20_000))})
    nvim.type(file, "typed")
    until("typed", lambda: "typed" in folder.read("a.txt"))
    folder.down()
    nvim.type(file, "typed away", 0)
    folder.outside("a.txt", lambda text: "".join(f"  {line}\n" for line in text.splitlines()))
    folder.up()
    began = time.monotonic()
    until("all of it", lambda: nvim.text(file) == folder.read("a.txt") and "typed away" in folder.read("a.txt"), 60)
    print(f"huge: caught up after {time.monotonic() - began:.1f} s")


def cursor_rule() -> None:
    """A whole line put exactly at a cursor in column 0 goes before it, in every window."""
    folder, nvim, file = shared("cursor", {"a.txt": "one\ntwo\nthree\n"})
    _ = nvim.lua("""vim.api.nvim_win_set_cursor(0, {2, 0}) vim.cmd('split') vim.cmd('vsplit')
        vim.api.nvim_win_set_cursor(0, {1, 0}) return ''""")
    where = """local at = {} for _, win in ipairs(vim.api.nvim_list_wins()) do
        local row, column = unpack(vim.api.nvim_win_get_cursor(win))
        local line = vim.api.nvim_buf_get_lines(0, row - 1, row, true)[1]
        table.insert(at, line .. ':' .. column) end table.sort(at) return table.concat(at, ' ')"""
    folder.outside("a.txt", lambda text: text.replace("two\n", "theirs\ntwo\n"))
    until("theirs", lambda: nvim.has(file, "theirs"))
    check(nvim.lua(where) == "one:0 two:0 two:0", nvim.lua(where))
    nvim.keys("i")
    folder.outside("a.txt", lambda text: "first\n" + text)
    until("first", lambda: nvim.has(file, "first"))
    nvim.keys("X<Esc>")
    check(nvim.lua(where) == "Xone:0 two:0 two:0", nvim.lua(where))
    nvim.keys("j0i")
    folder.outside("a.txt", lambda text: text.replace("theirs\n", "theirs\nlater\n"))
    until("later", lambda: nvim.has(file, "later"))
    nvim.keys("Y<Esc>")
    until("typed in its own line", lambda: "\nYtheirs\n" in folder.read("a.txt") or "\nYlater\n" in folder.read("a.txt"))


def ignored_file_and_deleted_file() -> None:
    folder, nvim, file = shared("deleted", {"a.txt": "alpha\n"})
    folder.down()
    (folder.path / "a.txt").unlink()
    folder.up()
    until("told", lambda: "no longer shared" in nvim.messages())
    nvim.type(file, "typed")
    check(not (folder.path / "a.txt").exists(), "created again")
    check(nvim.command("write") == "", nvim.messages())
    check("typed" in folder.read("a.txt"), "not saved")
    nvim.until_shared(file)
    both_ways(folder, nvim, "a.txt", "1")


def daemon_never_answers() -> None:
    """One that hangs from the start, or speaks otherwise: nothing may wait for it without a limit."""
    folder = Folder("mute", {"a.txt": "alpha\n"})
    with socket.socket(socket.AF_UNIX) as mute:
        here = os.open(folder.path / ".teamtypev", os.O_RDONLY)
        mute.bind(f"/proc/self/fd/{here}/socket")
        os.close(here)
        mute.listen()
        nvim = Nvim("mute")
        file = folder.path / "a.txt"
        nvim.open(file, shared=False)
        nvim.type(file, "typed")
        nvim.keys(":wq<CR>")
        until("the end", nvim.gone, 30)
    check("typed" in folder.read("a.txt"), "not saved")


def older_client() -> None:
    programs = WORK / "older"
    programs.mkdir()
    _ = (programs / "teamtypev").write_text("#!/bin/sh\necho 'unexpected argument --session' >&2\nexit 2\n")
    (programs / "teamtypev").chmod(0o755)
    folder = Folder("older", {"a.txt": "alpha\n"})
    nvim = Nvim("older", programs)
    file = folder.path / "a.txt"
    nvim.open(file, shared=False)
    until("told", lambda: "update TeamTypeV" in nvim.messages())
    nvim.type(file, "typed")
    check(nvim.command("write") == "", nvim.messages())
    check("typed" in folder.read("a.txt"), "not saved")


CASES: list[Callable[[], None]] = [
    *[lambda how=how: cut_during_a_patch(how) for how in ["error", "quit"]],
    write,
    *[lambda command=command: write_and_quit(command) for command in ["wq", "x", "wqa", "xa"]],
    write_autocommands,
    write_elsewhere_and_rename,
    reload,
    closed_and_reopened,
    saved_without_a_daemon,
    typed_before_the_daemon,
    saved_while_the_daemon_is_away,
    killed_daemon,
    killed_client,
    *[lambda daemon=daemon, command=command: client_gives_up(daemon, command)
      for daemon, command in [("up", "write"), ("down", "write!")]],
    others_text_is_asked_about,
    no_usable_store,
    *[lambda how=how: left(how, "none") for how in ["kill", "term", "hup", "quit"]],
    lambda: left("term", "same"),
    lambda: left("term", "rewrite"),
    two_neovims,
    *[lambda name=name, content=content: text_as_it_is(name, content) for name, content in [
        ("crlf", "one\r\ntwo\r\n"), ("no-last-newline", "one\ntwo"), ("bom", "\ufeffone\ntwo\n")]],
    not_utf_8,
    new_and_empty_files,
    read_only,
    huge,
    cursor_rule,
    ignored_file_and_deleted_file,
    older_client,
    a_line_of_another_waits_for_the_command,
    only_lines_below_a_selection_come_at_once,
    client_ended_while_a_patch_waits,
    an_unused_menu_does_not_hide_others_text,
    others_text_leaves_no_mark_inside_a_character,
    bytes_that_are_not_utf_8_wait_until_mended,
    refused_resume_deletes_no_text_of_others,
    *[lambda first=first: refused_resume_shares_again(first) for first in ["stopped", "connected"]],
    *[lambda ends=ends: broken_buffer_deletes_no_text_of_others(ends) for ends in ["client", "daemon"]],
    others_text_around_the_cursor_splits_no_character,
]

WAITING: list[Callable[[], None]] = [
    daemon_hangs,
    client_hangs,
    *[lambda who=who: ended_while_saving(who) for who in ["daemon", "client"]],
    quit_with_a_hung_daemon,
    interrupted_save,
    daemon_never_answers,
]


if __name__ == "__main__":
    raise SystemExit(run_cases(CASES, WAITING, 4))
