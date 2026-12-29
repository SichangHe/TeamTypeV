#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Sichang He
#
# SPDX-License-Identifier: AGPL-3.0-or-later
"""The servers that TeamTypeV otherwise uses on the internet, on this computer, until stopped.

- the real Iroh relay, `iroh-relay`, which passes traffic until a direct connection works
- the real Magic Wormhole mailbox server, for join codes, run by `uvx`
- a stand-in for the address server: it only keeps the signed records that daemons put there

Writes the options for `teamtypev share` and `join` into FILE, one word a line, once all answer.
About 100 MB of memory, very little CPU.
"""

import argparse
import os
import re
import signal
import subprocess
import sys
import threading
import time
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path

import documented

MAILBOX = ["uvx", "--exclude-newer", "2026-12-20", "--from", "twisted", "--with",
           "magic-wormhole-mailbox-server", "twist", "wormhole-mailbox"]
START_LIMIT_S = 40


class AddressServer(BaseHTTPRequestHandler):
    """`PUT` and `GET /pkarr/KEY`, as of <https://github.com/n0-computer/iroh/tree/main/iroh-dns-server>."""

    protocol_version = "HTTP/1.1"
    records: dict[str, bytes] = {}

    def answer(self, status: int, body: bytes = b"") -> None:
        self.send_response(status)
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        _ = self.wfile.write(body)

    def do_PUT(self) -> None:
        self.records[self.path] = self.rfile.read(int(self.headers["Content-Length"]))
        self.answer(204)

    def do_GET(self) -> None:
        record = self.records.get(self.path)
        self.answer(404) if record is None else self.answer(200, record)

    def log_message(self, format: str, *args: object) -> None:
        print(self.path, format % args, flush=True)


def port_of(process: subprocess.Popen[bytes], log: Path, pattern: str) -> str:
    """The free port that a server chose, which it only tells in its log."""
    deadline = time.monotonic() + START_LIMIT_S
    while time.monotonic() < deadline and process.poll() is None:
        if found := re.search(pattern, log.read_text()):
            return found[1]
        time.sleep(0.05)
    raise SystemExit(f"{process.args} did not start:\n{log.read_text()}")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    _ = parser.add_argument("--relay", required=True, help="the program `iroh-relay`")
    _ = parser.add_argument("file", type=Path)
    args = parser.parse_args()
    file: Path = args.file.resolve()
    _ = signal.signal(signal.SIGTERM, lambda *_: sys.exit(0))
    config = file.with_suffix(".relay.toml")
    _ = config.write_text('http_bind_addr = "127.0.0.1:0"\n'
                          "enable_quic_addr_discovery = false\nenable_metrics = false\n")
    servers: list[subprocess.Popen[bytes]] = []

    def start(name: str, *command: str) -> tuple[subprocess.Popen[bytes], Path]:
        log = file.with_suffix(f".{name}.log")
        with log.open("wb") as out:
            servers.append(subprocess.Popen(command, stdin=subprocess.DEVNULL, stdout=out, stderr=out,
                                            env=dict(os.environ, RUST_LOG="info", NO_COLOR="1")))
        return servers[-1], log

    try:
        relay = start("relay", args.relay, "--config-path", str(config))
        documented.record(MAILBOX)
        mailbox = start("mailbox", *MAILBOX, "--port", "tcp:0:interface=127.0.0.1",
                        "--channel-db", ":memory:")
        addresses = ThreadingHTTPServer(("127.0.0.1", 0), AddressServer)
        threading.Thread(target=addresses.serve_forever, daemon=True).start()
        options = [
            "--iroh-relay", f"http://127.0.0.1:{port_of(*relay, r'serving on 127.0.0.1:(\d+)')}",
            "--iroh-pkarr-relay", f"http://127.0.0.1:{addresses.server_port}/pkarr",
            # Nobody may own a name in `.invalid`, so the DNS never answers with an address.
            "--iroh-dns-domain", "teamtypev.invalid",
            "--magic-wormhole-relay",
            f"ws://127.0.0.1:{port_of(*mailbox, r'PrivacyEnhancedSite starting on (\d+)')}/v1",
        ]
        ready = file.with_suffix(".new")
        _ = ready.write_text("\n".join(options) + "\n")
        _ = ready.rename(file)
        signal.pause()
    finally:
        for server in servers:
            server.terminate()
        for server in servers:
            _ = server.wait()


if __name__ == "__main__":
    main()
