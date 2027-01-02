#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Sichang He
#
# SPDX-License-Identifier: AGPL-3.0-or-later
"""Type the commands of the user documentation as it shows them, and check what they do.

`documented.py` then checks that none was left out. Run by `whole_product.py`.
"""

import os
import re
import shlex
import shutil
import signal
import subprocess
import time
from collections.abc import Callable
from contextlib import ExitStack
from pathlib import Path

import documented

WORK = Path.cwd()
ANN = {"HOME": str(WORK / "ann")}
LIMIT_S = 30
CONNECTED = r"Editor #\d+ connected"


def check(good: bool, what: str) -> None:
    if not good:
        raise SystemExit(f"FAIL: {what}")


def eventually(probe: Callable[[], object], what: str) -> None:
    deadline = time.monotonic() + LIMIT_S
    while not probe():
        check(time.monotonic() < deadline, f"timed out waiting: {what}")
        time.sleep(0.05)


def text(path: Path) -> str:
    return path.read_text() if path.exists() else ""


def sh(script: str, cwd: Path, shell: str = "bash", env: dict[str, str] | None = None, stdin: str = "",
       status: int = 0) -> str:
    """Runs lines in a shell, as typed there one after the other, and returns what they print."""
    for line in script.strip().splitlines():
        documented.record(shlex.split(line, comments=True))
    options = {"bash": ["--noprofile", "--norc"], "zsh": ["-f"], "fish": ["--no-config"]}[shell]
    try:
        result = subprocess.run([shell, *options, "-c", script], cwd=cwd, env={**os.environ, **(env or {})},
                                input=stdin, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                timeout=LIMIT_S)
    except subprocess.TimeoutExpired as slow:
        raise SystemExit(f"FAIL: {shell} in {cwd}: {script}\ndid not end in {LIMIT_S} s:\n{slow.output}") from None
    check(result.returncode == status, f"{shell} in {cwd}: {script}\nended with {result.returncode}:\n{result.stdout}")
    return result.stdout


class Running:
    """`teamtypev share` or `join`, until Ctrl+C."""

    def __init__(self, command: str, cwd: Path, answer: str = "", env: dict[str, str] | None = None) -> None:
        documented.record(shlex.split(command))
        self.log = WORK / f"{cwd.name}-{time.monotonic_ns()}.log"
        with self.log.open("wb") as out:
            self.process = subprocess.Popen(["bash", "-c", f"exec env {command}"], cwd=cwd, stdin=subprocess.PIPE,
                                            stdout=out, stderr=out, env={**os.environ, **(env or {})})
        assert self.process.stdin
        _ = self.process.stdin.write(answer.encode())
        self.process.stdin.close()

    def __enter__(self) -> "Running":
        return self

    def __exit__(self, *_: object) -> None:
        self.stop()

    def printed(self, pattern: str) -> str:
        """Waits until it prints the pattern; returns the pattern's group."""
        eventually(lambda: re.search(pattern, text(self.log)) or self.process.poll() is not None, pattern)
        found = re.search(pattern, text(self.log))
        check(found is not None, f"{self.process.args} ended without printing {pattern}:\n{text(self.log)}")
        assert found
        return found[found.re.groups]

    def stop(self) -> None:
        """Ctrl+C has to end it."""
        self.process.send_signal(signal.SIGINT)
        try:
            _ = self.process.wait(10)
        except subprocess.TimeoutExpired:
            self.process.kill()
            _ = self.process.wait()
            check(False, f"Ctrl+C did not stop {self.process.args}:\n{text(self.log)}")


def help_pages() -> None:
    for command in ["--version", "guide", "guide files", "guide slow", "guide history", "guide git",
                    "help share", "help join", "help agent-edit"]:
        check(len(sh(f"teamtypev {command}", WORK).strip()) > 5, f"teamtypev {command} prints nothing")


def agent(host: Path, guest: Path) -> None:
    check("line 1" in sh("teamtypev agent-read --file notes.md", guest), "agent-read lacks the file's text")
    for number in range(2, 9):
        _ = sh(f"teamtypev agent-edit --file notes.md --old 'line {number - 1}' --new $'line {number - 1}\\nline {number}'",
               guest)
        eventually(lambda: f"line {number}\n" in text(host / "notes.md"), f"line {number} at the sharer")
    with (host / "notes.md").open("a") as file:
        _ = file.write("from the sharer\n")
    eventually(lambda: "from the sharer" in text(guest / "notes.md"), "the sharer's line at the joiner")
    changes = sh("teamtypev agent-diff --file notes.md", guest)
    check("+from the sharer" in changes and "+line 8" not in changes, f"agent-diff shows:\n{changes}")


def history(host: Path, guest: Path) -> None:
    newest = text(host / "notes.md")
    versions = sh("teamtypev history list notes.md", guest)
    check(len(versions.splitlines()) >= 9, f"history list shows fewer versions than edits:\n{versions}")
    old = sh("teamtypev history show notes.md --at 7", guest)
    before = sh("teamtypev history show notes.md --at 6", guest)
    added = set(old.splitlines()) - set(before.splitlines())
    changes = sh("teamtypev history diff notes.md --from 6 --to 7   # what changed", guest)
    check(len(added) == 1 and f"+{added.pop()}" in changes, f"history diff shows:\n{changes}")
    preview = sh("teamtypev history restore notes.md --at 7    # show what a restore would change", guest)
    check("-from the sharer" in preview, f"history restore without --yes shows:\n{preview}")
    check(text(host / "notes.md") == newest, "history restore without --yes changed the file")
    _ = sh("teamtypev history restore notes.md --at 7 --yes   # do it", guest)
    for folder in (guest, host):
        eventually(lambda: text(folder / "notes.md") == old, f"the restored version in {folder}")


def git(host: Path, guest: Path) -> None:
    ordinary = sh("git --no-pager -c color.ui=false status", host)
    check("notes.md" in ordinary, "Git does not see the edits")
    check(sh("teamtypev git status", guest) == ordinary, "`teamtypev git status` differs from Git at the sharer")
    check("+line 2" in sh("teamtypev git diff", guest), "`teamtypev git diff` lacks the edits")
    _ = sh('teamtypev git add notes.md\nteamtypev git commit -m "Update notes"', guest)
    check(sh("git log -1 --format=%s", host) == "Update notes\n", "the commit is not at the sharer")
    ordinary = sh("git --no-pager -c color.ui=false status", host)
    script = "source .teamtypev/activate       # bash or zsh\ngit status\ndeactivate"
    for shell in ("bash", "zsh", "fish"):
        lines = script.replace("activate  ", "activate.fish  ") if shell == "fish" else script
        shown = sh(lines, guest, shell)
        check(shown == ordinary, f"`git status` in an activated {shell} shows:\n{shown}")
    _ = sh("teamtypev --directory " + shlex.quote(str(guest)) + " git status", WORK)
    _ = sh("git switch -c side\ngit switch -\ngit pull\ngit config user.name", host)
    with (guest / "notes.md").open("a") as file:
        _ = file.write("unwanted\n")
    _ = sh("source .teamtypev/activate\ngit restore notes.md", guest)
    check("unwanted" not in text(guest / "notes.md") + text(host / "notes.md"), "`git restore` left the edit")


def git_in_a_terminal(host: Path, guest: Path) -> None:
    editor = WORK / "editor"
    _ = editor.write_text('#!/bin/sh\necho "Typed in an editor" >"$1"\n')
    editor.chmod(0o755)
    _ = sh(f"git config core.editor {shlex.quote(str(editor))}", host)
    with (guest / "notes.md").open("a") as file:
        _ = file.write("picked\n")
    for line in ("git add -p", "git commit"):
        documented.record(line.split())
    lines = "source .teamtypev/activate; git add -p && git commit"
    # `script` gives the command a terminal, and ends it when its input ends.
    terminal = subprocess.Popen(["script", "--quiet", "--return", "--command", f"bash --norc -c '{lines}'", "/dev/null"],
                                cwd=guest, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    assert terminal.stdin and terminal.stdout
    shown = b""
    while b"Stage this hunk" not in shown and (chunk := os.read(terminal.stdout.fileno(), 4096)):
        shown += chunk
    _ = terminal.stdin.write(b"y\n")
    terminal.stdin.flush()
    shown += terminal.stdout.read()
    terminal.stdin.close()
    check(terminal.wait(LIMIT_S) == 0, f"{lines} shows:\n{shown.decode(errors='replace')}")
    check(sh("git log -1 --format=%s", host) == "Typed in an editor\n", "the commit from a terminal is missing")


def outside_changes(host: Path, guest: Path) -> None:
    (WORK / "elsewhere").mkdir()
    _ = (WORK / "elsewhere/file").write_text("b\na\n")
    _ = sh("touch new_file\ncp ../elsewhere/file .", guest)
    eventually(lambda: (host / "new_file").exists() and text(host / "file") == "b\na\n", "new files at the sharer")
    _ = sh("echo more >> file", guest)
    eventually(lambda: text(host / "file") == "b\na\nmore\n", "an appended line at the sharer")
    _ = sh("sort -o file file", guest)
    eventually(lambda: text(host / "file") == "a\nb\nmore\n", "the sorted file at the sharer")
    _ = sh("rm file", guest)
    eventually(lambda: not (host / "file").exists(), "the deletion at the sharer")


def own_clones(host: Path) -> None:
    """git-integration-manual.md: a colleague pushed what is already in the files here."""
    colleague = WORK / "colleague"
    _ = sh("git push -q", host)
    _ = sh(f"git clone -q upstream.git {colleague.name}", WORK)
    for folder in (colleague, host):
        with (folder / "notes.md").open("a") as file:
            _ = file.write("the same line\n")
    _ = sh("git commit -qam same\ngit push -q", colleague)
    _ = sh("    git fetch\n    git reset @{u}", host)
    check(sh("git status --porcelain --untracked-files=no", host) == "", "the clones differ after `git reset @{u}`")


def names_on_commits(host: Path, guest: Path) -> None:
    (WORK / "ann").mkdir()
    _ = (WORK / "ann/.gitconfig").write_text("[user]\nname = Ann Lee\nemail = ann@example.org\n")
    for options in ("--allow-git-identity 'Ann Lee <ann@example.org>' --allow-git-identity 'Bo <bo@example.org>'",
                    "--allow-any-git-identity"):
        with Running(f"teamtypev share {options}", host) as sharer, Running("teamtypev join", guest) as joiner:
            _ = sharer.printed("Sharing '")
            _ = joiner.printed("Connected|connected")
            _ = sh("teamtypev git commit --allow-empty -m Mine", guest, env=ANN)
            who = sh("git log -1 --format='%an <%ae>'", host)
            check(who == "Ann Lee <ann@example.org>\n", f"with {options} the commit is by {who}")


def shared_notes() -> None:
    """shared-notes.md: join with the secret address."""
    server = WORK / "server"
    laptop = WORK / "laptop"
    server.mkdir()
    laptop.mkdir()
    _ = sh("mkdir notes\ncd notes", server)
    _ = (server / "notes/todo.md").write_text("buy milk\n")
    with ExitStack() as running:
        sharer = running.enter_context(Running("teamtypev share --show-secret-address", server / "notes", "y\n"))
        address = sharer.printed(r"peer=(\S+)")
        _ = sh(f'mkdir -p notes/.teamtypev\ncd notes\necho "peer={address}" >> .teamtypev/config', laptop)
        _ = running.enter_context(Running("teamtypev join", laptop / "notes"))
        eventually(lambda: text(laptop / "notes/todo.md") == "buy milk\n", "the notes on the laptop")


def for_plugin_developers() -> None:
    playground = WORK / "playground"
    playground.mkdir()
    (WORK / "tools").symlink_to(documented.ROOT / "tools")
    _ = (playground / "file").write_text("text\n")
    programs = WORK / "programs"
    programs.mkdir()
    (programs / "python").symlink_to(shutil.which("python3") or "python3")
    path = {"PATH": f"{programs}:{os.environ['PATH']}"}
    plugin = shlex.quote(f"set runtimepath^={documented.ROOT / 'nvim-plugin'}")
    nvim = f"nvim --headless --clean --cmd {plugin}"
    with Running("RUST_LOG=teamtypev=debug teamtypev --directory playground share", WORK, "y\n") as sharer:
        _ = sharer.printed("Listening on UNIX socket: ")
        check("Content-Length" in sh("python tools/dummy-jsonrpc.py playground/file", WORK, env=path), "no message")
        _ = sh("python tools/dummy-jsonrpc.py playground/file | teamtypev --directory playground client", WORK, env=path)
        _ = (playground / "saving").write_text('{"base": "text\\n", "text": "text\\n", "session": "run"}')
        _ = sh("{ printf 'Content-Length: %d\\r\\n\\r\\n' \"$(wc -c < playground/saving)\"; cat playground/saving; } "
               "| teamtypev --directory playground save playground/file", WORK)
        second = WORK / "directory2"
        second.mkdir()
        with Running(f"teamtypev join {sharer.printed(r'teamtypev join (\d\S+)')}", second, "y\n") as joiner:
            eventually((second / "file").exists, "the file in the second directory")
            for folder, daemon in (("playground", sharer), ("directory2", joiner)):
                n_editors = len(re.findall(CONNECTED, text(daemon.log)))
                editing = subprocess.Popen(["bash", "-c", f"exec {nvim} {folder}/file"], cwd=WORK,
                                           stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL,
                                           stderr=subprocess.DEVNULL)
                documented.record(["nvim", f"{folder}/file"])
                try:
                    eventually(lambda: len(re.findall(CONNECTED, text(daemon.log))) > n_editors,
                               f"`nvim {folder}/file` connects")
                finally:
                    editing.terminate()
                    _ = editing.wait()
    with Running("teamtypev share --directory playground", WORK) as sharer:
        _ = sharer.printed("Sharing '")


def main() -> None:
    host = WORK / "project"
    host.mkdir()
    _ = (host / "notes.md").write_text("line 1\n")
    _ = sh("git init -q -b main\ngit add .\ngit commit -qm First\ngit init -q -b main --bare ../upstream.git\n"
           "git remote add origin ../upstream.git\ngit push -qu origin main", host)
    help_pages()
    with ExitStack() as running:
        sharer = running.enter_context(Running("teamtypev share", host, "y\n"))
        code = sharer.printed(r"teamtypev join (\d\S+)")
        _ = sh("mkdir shared-project\ncd shared-project", WORK)
        guest = WORK / "shared-project"
        _ = running.enter_context(Running(f"teamtypev join {code}", guest, "y\n"))
        eventually(lambda: text(guest / "notes.md") == "line 1\n", "the sharer's file at the joiner")
        agent(host, guest)
        history(host, guest)
        git(host, guest)
        git_in_a_terminal(host, guest)
        outside_changes(host, guest)
        _ = sh("teamtypev perf", guest)
    names_on_commits(host, guest)
    own_clones(host)
    shared_notes()
    for_plugin_developers()


if __name__ == "__main__":
    main()
