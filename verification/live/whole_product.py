#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Sichang He
#
# SPDX-License-Identifier: AGPL-3.0-or-later
"""Use a built `teamtypev` as people do, and print only what fails.

    python3 verification/live/whole_product.py target/debug/teamtypev

🧑 "actually run the real thing E2E under fully realistic scenarios for the real purpose. Tests MUST
pass 100% of the time: a flaky test means the test or the code is wrong; perfectly reliably clean up
e.g. spawned child processes." "write them into a single script which only reports failures"

See `whole_product.md`. Linux with systemd only. Uses about 4 CPU cores and 2 GB of memory for
1 to 2 minutes; systemd holds each part to 100 processes and threads, 1500 MB and its time.
"""

import argparse
import os
import shutil
import signal
import subprocess
import sys
import tempfile
import time
from collections import Counter
from collections.abc import Mapping
from dataclasses import dataclass, field
from pathlib import Path

import documented

LIVE = Path(__file__).resolve().parent
TASKS_MAX = 100
MEMORY_MAX_MB = 1500
EXPECTED_FAILURE = 3
"""Exit status of a part that found just the fault that its `expected_failure` names."""


@dataclass(frozen=True)
class Part:
    """A program that shares, joins and edits in a folder of its own, and fails with a message."""

    command: list[str]
    env: Mapping[str, str] = field(default_factory=dict)
    limit_factor: int = 1
    """Times `--limit-s`."""
    expected_failure: str = ""
    """Why it fails today. It then has to: once it passes, remove this."""


PARTS = {
    "commands": Part(["python3", str(LIVE / "commands.py")]),
    "editors": Part(["python3", str(LIVE / "editors.py")]),
    "people": Part(["bash", str(LIVE / "people.sh")], {"N_PEOPLE": "3", "N_ROUNDS": "5"}),
    "chaos": Part(["python3", str(LIVE / "chaos.py"), "--work", "chaos", "--people", "3", "--rounds", "1",
                   "--settle-limit-s", "90"], limit_factor=2),
    "history": Part(["bash", str(LIVE / "history.sh")]),
    "git": Part(["bash", str(LIVE / "git_forward.sh")], {"LONG_S": "3"}),
    "terminal": Part(["python3", str(LIVE / "git_terminal.py")]),
    "stopped editor": Part(
        ["python3", str(LIVE / "stopped_editor.py")],
        expected_failure="an editor that stops reading freezes its daemon; the branch robust-queues fixes that"),
}

# The name people type. It adds this computer's servers and keeps each command for `documented.py`.
WRAPPER = """#!/bin/bash
words=("$@")
n_before=1
[ "${words[0]-}" = --directory ] && n_before=3
case ${words[n_before - 1]-} in
share | join)
    mapfile -t servers <"$SERVERS"
    words=("${words[@]:0:n_before}" "${servers[@]}" "${words[@]:n_before}")
    ;;
esac
printf '%s\\n' teamtypev "${words[@]}" >"$RAN/$EPOCHREALTIME-$$"
exec "$REAL_TEAMTYPEV" "${words[@]}"
"""


@dataclass
class Scope:
    """A program and everything it starts, which systemd limits and can stop as a whole."""

    unit: str
    limit_s: int
    systemd: tuple[str, ...]
    process: subprocess.Popen[bytes]

    def stop(self) -> None:
        """Also if it ended already: what it started may still run."""
        user = [] if self.systemd else ["--user"]
        while True:
            ended = self.process.poll() is not None
            _ = subprocess.run([*self.systemd, "systemctl", *user, "kill", "-s", "KILL", f"{self.unit}.scope"],
                               stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
            if ended:
                return
            # It may have been stopped before systemd knew the scope; then once more.
            time.sleep(0.1)


def systemd_access() -> tuple[str, ...]:
    """What to put before systemd's commands: nothing for the user's own systemd, else `sudo`."""
    _ = os.environ.setdefault("XDG_RUNTIME_DIR", f"/run/user/{os.getuid()}")
    probe = ["systemd-run", "--user", "--scope", "--quiet", "true"]
    if subprocess.run(probe, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL).returncode == 0:
        return ()
    sudo = ("sudo", "--non-interactive")
    if subprocess.run([*sudo, "systemd-run", "--scope", "--quiet", "true"]).returncode == 0:
        return sudo
    raise SystemExit("systemd-run works neither for this user nor with sudo. Without it nothing limits "
                     "the processes that a fault may start, so nothing is run.")


def start(name: str, command: list[str], env: Mapping[str, str], work: Path, limit_s: int,
          systemd: tuple[str, ...]) -> Scope:
    unit = f"teamtypev-check-{os.getpid()}-{name.replace(' ', '-')}"
    who = [f"--uid={os.getuid()}", f"--gid={os.getgid()}"] if systemd else ["--user"]
    folder = work / name.replace(" ", "-")
    folder.mkdir()
    words = [f"{key}={value}" for key, value in {**env, "TMPDIR": str(folder)}.items()]
    with (folder / "output").open("wb") as out:
        process = subprocess.Popen(
            [*systemd, "systemd-run", *who, "--scope", "--quiet", "--collect", f"--unit={unit}",
             "-p", f"TasksMax={TASKS_MAX}", "-p", f"MemoryMax={MEMORY_MAX_MB}M", "-p", "MemorySwapMax=0",
             "-p", f"RuntimeMaxSec={limit_s}", "-p", "TimeoutStopSec=2", "env", "--ignore-environment", *words,
             sys.executable, "-B", str(LIVE / "whole_product.py"), "--guard", *command],
            cwd=folder, stdin=subprocess.DEVNULL, stdout=out, stderr=out, start_new_session=True)
    return Scope(unit, limit_s, systemd, process)


def guard(command: list[str]) -> int:
    """Runs a part inside its scope. Fails if the part leaves a process behind."""
    status = subprocess.run(command).returncode
    group = Path("/proc/self/cgroup").read_text().strip().split(":", 2)[2]
    members = Path(f"/sys/fs/cgroup{group}/cgroup.procs")
    deadline = time.monotonic() + 5
    while left := set(members.read_text().split()) - {str(os.getpid())}:
        if time.monotonic() > deadline:
            lines = [Path(f"/proc/{pid}/cmdline") for pid in left]
            commands = Counter(line.read_text().replace("\0", " ") for line in lines if line.exists())
            for command_left, count in commands.most_common(5):
                print(f"FAIL: left running {count} times: {command_left}")
            return status or 1
        time.sleep(0.1)
    if "max 0\n" not in Path(f"/sys/fs/cgroup{group}/pids.events").read_text():
        print(f"FAIL: it wanted more than {TASKS_MAX} processes and threads")
        return status or 1
    return status


def environment(work: Path, binary: Path) -> dict[str, str]:
    """A computer on which nobody set up anything yet, except a name for Git."""
    programs = work / "bin"
    home = work / "home"
    ran = work / "ran"
    for folder in (programs, home, ran):
        folder.mkdir()
    wrapper = programs / "teamtypev"
    _ = wrapper.write_text(WRAPPER)
    wrapper.chmod(0o755)
    _ = (home / ".gitconfig").write_text("[user]\nname = Ada\nemail = ada@example.org\n")
    env = {
        "PATH": f"{programs}:{os.environ['PATH']}",
        "HOME": str(home),
        "LANG": "C.UTF-8",
        "TERM": "xterm-256color",
        "REAL_TEAMTYPEV": str(binary),
        "SERVERS": str(work / "servers"),
        "RAN": str(ran),
        "TEAMTYPEV_BINARY": str(wrapper),
        # As on a small laptop; otherwise each daemon starts a thread per CPU core.
        "TOKIO_WORKER_THREADS": "2",
        "RAYON_NUM_THREADS": "1",
        "PYTHONDONTWRITEBYTECODE": "1",
    }
    if emacs := os.environ.get("TEAMTYPEV_EMACS_BINARY"):
        env["TEAMTYPEV_EMACS_BINARY"] = emacs
    return env


def judge(name: str, part: Part, scope: Scope, output: str) -> str:
    """What to report about a part that ended; empty if it did as expected."""
    status = scope.process.returncode
    if part.expected_failure and status == EXPECTED_FAILURE:
        print(f"expected failure of {name!r}: {part.expected_failure}")
        return ""
    if part.expected_failure and status == 0:
        return "it passes now: remove its `expected_failure`"
    if status in (-signal.SIGTERM, 128 + signal.SIGTERM, -signal.SIGKILL, 128 + signal.SIGKILL):
        return f"stopped at the limit of {scope.limit_s} s or {MEMORY_MAX_MB} MB\n{output}"
    return f"status {status}\n{output}" if status else ""


def run(args: argparse.Namespace, work: Path) -> list[str]:
    systemd = systemd_access()
    env = environment(work, args.binary.resolve(strict=True))
    scopes: dict[str, Scope] = {}
    failures: list[str] = []
    try:
        # `uvx` keeps what it downloaded in the real home folder.
        network = start("network", ["python3", str(LIVE / "local_network.py"), "--relay", args.relay,
                                    env["SERVERS"]],
                        {**env, "HOME": os.environ["HOME"]}, work, args.limit_s * 3, systemd)
        scopes["network"] = network
        while not Path(env["SERVERS"]).exists():
            if network.process.poll() is not None:
                return [f"the servers did not start\n{(work / 'network/output').read_text()}"]
            time.sleep(0.05)
        for name in args.part or PARTS:
            part = PARTS[name]
            scopes[name] = start(name, part.command, {**env, **part.env}, work, args.limit_s * part.limit_factor,
                                 systemd)
        for name, scope in scopes.items():
            if name == "network":
                continue
            _ = scope.process.wait()
            output = (work / name.replace(" ", "-") / "output").read_text(errors="replace")
            if problem := judge(name, PARTS[name], scope, "\n".join(output.splitlines()[-args.lines:])):
                failures.append(f"{name}: {problem}")
    finally:
        for scope in scopes.values():
            scope.stop()
    # A part that failed did not come to all its commands.
    if not args.part and not failures:
        failures += documented.problems(Path(env["RAN"]))
    return failures


def main() -> int:
    if sys.argv[1:2] == ["--guard"]:
        return guard(sys.argv[2:])
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    _ = parser.add_argument("binary", type=Path, help="the program to check")
    _ = parser.add_argument("--part", action="append", choices=PARTS, help="only this part; repeat for more")
    _ = parser.add_argument("--relay", default="iroh-relay", help="""the program `iroh-relay` if it is not on the PATH;
        `cargo install --locked iroh-relay@1.0.2 --features server` builds it""")
    _ = parser.add_argument("--limit-s", type=int, default=60, help="time for each part (default: %(default)s)")
    _ = parser.add_argument("--lines", type=int, default=40, help="lines shown of a failed part (default: %(default)s)")
    _ = parser.add_argument("--without-emacs", action="store_true", help="where Emacs is not installed")
    args = parser.parse_args()
    needed = ["git", "uvx", "nvim", "bash", "zsh", "fish", args.relay]
    if not args.without_emacs:
        needed.append(os.environ.get("TEAMTYPEV_EMACS_BINARY", "emacs"))
    if missing := [program for program in needed if not shutil.which(program)]:
        raise SystemExit(f"Not installed: {', '.join(missing)}")
    _ = signal.signal(signal.SIGTERM, lambda *_: sys.exit(1))
    work = Path(tempfile.mkdtemp(prefix="ttv-check.", dir="/tmp"))
    failures = ["interrupted"]
    try:
        failures = run(args, work)
    finally:
        if failures:
            print(f"kept {work}")
        else:
            shutil.rmtree(work)
    for failure in failures:
        print(f"FAIL: {failure}")
    return bool(failures)


if __name__ == "__main__":
    sys.exit(main())
