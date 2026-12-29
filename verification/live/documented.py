#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Sichang He
#
# SPDX-License-Identifier: AGPL-3.0-or-later
"""Every command that the user documentation shows is run by `whole_product.py`, or skipped here
with a reason. Run alone, prints the commands found."""

import os
import re
import shlex
import uuid
from fnmatch import fnmatchcase
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PAGES = [ROOT / "README.md", *sorted((ROOT / "book/src").glob("*.md")),
         *sorted((ROOT / "crates/teamtype/src/guide").glob("*.md"))]

PROGRAMS = {"cargo", "code", "cp", "curl", "deactivate", "direnv", "echo", "git", "iroh-dns-server", "iroh-relay",
            "mkdir", "nvim", "python", "resolvectl", "rm", "sh", "sort", "source", "sudo", "teamtypev", "touch", "uvx"}
"""A command outside a shell block starts with one of these; in a shell block, every line is one."""

INSTALLER = "installing and removing; `verification/test_install.py` runs the installer"
OTHER_SERVER = "the test takes a free port and a stand-in for the address server; see `local_network.py`"
SKIPPED = {
    "curl -fsSL https://raw.githubusercontent.com/SichangHe/TeamTypeV/main/install.sh | sh": INSTALLER,
    "sh -s --": INSTALLER,
    "sh -s -- --editor code": INSTALLER,
    "rm ~/.local/bin/teamtypev": INSTALLER,
    "rm -r ~/.local/share/nvim/site/pack/plugins/start/teamtypev": INSTALLER,
    "rm ~/.config/nvim/lua/plugins/teamtypev-installer.lua": INSTALLER,
    "rm -r ~/.local/share/teamtypev": INSTALLER,
    "code --uninstall-extension SichangHe.teamtypev": INSTALLER,
    "cargo build --locked --release": "the test gets a built program",
    "cargo install iroh-dns-server@0.35.0": OTHER_SERVER,
    "iroh-dns-server": OTHER_SERVER,
    "cargo install iroh-relay@1.0.2 --features=server": "the test gets a built `iroh-relay`",
    "iroh-relay --dev": OTHER_SERVER,
    "resolvectl status": "changes the DNS of the computer",
    "sudo resolvectl dns <interface> 127.0.0.1:5300": "changes the DNS of the computer",
    "sudo resolvectl domain <interface> '~irohdns.example'": "changes the DNS of the computer",
    "direnv allow": "needs direnv; `source .teamtypev/activate`, which it runs, is checked",
    "rm <dir>/.teamtypev/socket; nc -lk -U <dir>/.teamtypev/socket": "for looking at what a plugin sends, by hand",
}

FENCED = re.compile(r"^[ \t]*```(\w*)\n(.*?)^[ \t]*```", re.DOTALL | re.MULTILINE)
PLACEHOLDER = re.compile(r"Name <email>|<[^<>]+>|\.\.\.|\bARGS\b|\bNAME\b|SECRET_ADDRESS|\b\d+-[a-z]+-[a-z]+\b|/path/to/shared|\[[A-Z]+\]"
                         r"|(?:http|ws)://localhost\S*|irohdns\.example")


def program(command: str) -> str:
    return next((word for word in command.split() if not re.match(r"[A-Z_]+=", word)), "")


def documented() -> dict[str, str]:
    """Each command, to the page that shows it first."""
    found: dict[str, str] = {}
    for page in PAGES:
        text = page.read_text()
        commands: list[str] = []
        for language, block in FENCED.findall(text):
            lines = [re.sub(r"\s+#.*", "", f" {line}").strip() for line in block.splitlines()]
            if language in ("sh", "bash"):
                commands += lines
            elif not language:
                # Two spaces separate a command from its explanation.
                commands += [re.split(r" {2,}", line)[0] for line in lines if program(line) in PROGRAMS]
        prose = FENCED.sub("", text)
        indented = re.findall(r"^ {4,}(\S.*)$", prose, re.MULTILINE)
        # A program's name alone, inside a sentence, is no command.
        inline = [span for span in re.findall(r"`([^`\n]+)`", prose) if " " in span or span == "deactivate"]
        commands += [span for span in indented + inline if program(span) in PROGRAMS]
        for command in commands:
            if command:
                _ = found.setdefault(command, str(page.relative_to(ROOT)))
    return found


def record(words: list[str]) -> None:
    """Notes that a command runs, for `problems`. The `teamtypev` of the test does so itself."""
    if folder := os.environ.get("RAN"):
        _ = (Path(folder) / str(uuid.uuid4())).write_text("".join(f"{word}\n" for word in words))


def words(command: str) -> list[str]:
    pattern = PLACEHOLDER.sub("*", command)
    try:
        return shlex.split(pattern)
    except ValueError:
        return pattern.split()


def covers(ran: list[str], shown: list[str]) -> bool:
    """Whether all words shown occur in the command that ran, in the same order."""
    rest = iter(ran)
    return ran[:1] == shown[:1] and all(any(fnmatchcase(word, pattern) for word in rest) for pattern in shown)


def problems(ran_folder: Path) -> list[str]:
    """`ran_folder` has a file for each command that ran, with one word a line."""
    ran = [file.read_text().split("\n")[:-1] for file in ran_folder.iterdir()]
    shown = documented()
    found = [f"{page} shows `{command}`, which nothing here runs: run it in `commands.py`, or skip it in "
             "`documented.py` with a reason"
             for command, page in shown.items()
             if command not in SKIPPED and not any(covers(words_, words(command)) for words_ in ran)]
    return found + [f"no page shows `{command}` any more: remove it from `SKIPPED` in `documented.py`"
                    for command in SKIPPED if command not in shown]


if __name__ == "__main__":
    for command, page in documented().items():
        print(f"{'skipped' if command in SKIPPED else '       '} {page}: {command}")
