# SPDX-FileCopyrightText: 2026 Sichang He
#
# SPDX-License-Identifier: AGPL-3.0-or-later
"""Refuses a built program that is older than its source, so that no test judges an old one."""

import re
from pathlib import Path


def require_fresh(binary: Path) -> None:
    """Cargo lists the sources of `target/…/teamtypev` in `teamtypev.d`; a downloaded one has no such list."""
    listing = binary.with_name(f"{binary.name}.d")
    if not listing.is_file():
        return
    sources = [Path(name.replace("\\ ", " ")) for name in re.split(r"(?<!\\) ", listing.read_text().split(": ", 1)[1].strip())]
    built = binary.stat().st_mtime
    if newer := [source for source in sources if not source.exists() or source.stat().st_mtime > built]:
        raise SystemExit(f"{binary} is older than {newer[0]}: build it first, with `cargo build --profile test`")
