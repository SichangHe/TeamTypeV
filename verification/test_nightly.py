#!/usr/bin/env python3
# SPDX-License-Identifier: AGPL-3.0-or-later
"""Run the shell parts of `nightly.yml` against a stand-in for `gh`."""

import json
import os
from pathlib import Path
import subprocess
import tempfile
import textwrap
import unittest

ROOT = Path(__file__).resolve().parents[1]
SHA = "a" * 40
CHECKS = ["general", "whole-product", "proofs", "reuse"]
ASSETS = [
    "teamtypev-x86_64-linux-static.tar.gz",
    "teamtypev-aarch64-linux-static.tar.gz",
    "teamtypev-universal-apple-darwin.tar.gz",
    "teamtypev-nvim.tar.gz",
    "teamtypev.el",
    "teamtypev.vsix",
]
# Answers what `gh` would after `--jq`, from `state.json`, and records what would change GitHub.
GH = r"""#!/usr/bin/env python3
import json, sys
from pathlib import Path
state = json.loads(Path("state.json").read_text())
args = sys.argv[1:]
if args[0] == "api" and "head_sha" in " ".join(args):
    print("\n".join("\t".join(run) for run in state["runs"]))
elif args[0] == "api":
    print(state["build_run"])
elif args[1] == "view" and args[2] == "build-1":
    print(state["is_draft"], state["sha"])
elif args[1] == "download":
    for name in state["assets"]:
        Path(args[args.index("--dir") + 1], name).touch()
elif args[1] == "list":
    print("\n".join(state["public"]))
elif args[1] != "view":
    with Path("done").open("a") as done:
        print(*args[1:], file=done)
"""


def passed(name: str, conclusion: str = "success", status: str = "completed") -> list[str]:
    return [f".github/workflows/{name}.yml", status, conclusion]


def publish(*args: str, **changes: object) -> tuple[subprocess.CompletedProcess[str], str]:
    """What `publish_nightly.sh build-1` says and does, when all is well but for `changes`."""
    state = {
        "runs": [passed(name) for name in CHECKS],
        "build_run": "success",
        "is_draft": "false",
        "sha": SHA,
        "assets": ASSETS,
        "public": ["nightly", "build-0", "build-1", "mac-1"],
        **changes,
    }
    with tempfile.TemporaryDirectory(prefix="teamtypev-nightly-") as directory:
        for name, script in {"gh": GH, "git": "#!/bin/sh\necho git \"$@\" >>done\n"}.items():
            Path(directory, name).write_text(script)
            Path(directory, name).chmod(0o755)
        Path(directory, "state.json").write_text(json.dumps(state))
        result = subprocess.run(
            [ROOT / "tools/publish_nightly.sh", "build-1", *args],
            cwd=directory,
            env={
                "PATH": f"{directory}:{os.environ['PATH']}",
                "TMPDIR": directory,
                "GITHUB_REPOSITORY": "owner/repository",
                "GITHUB_REF_NAME": "main",
            },
            capture_output=True,
            text=True,
            timeout=20,
            check=False,
        )
        done = Path(directory, "done")
        return result, done.read_text() if done.exists() else ""


class PublishTests(unittest.TestCase):
    def assert_refused(self, why: str, *args: str, **changes: object) -> None:
        result, done = publish(*args, **changes)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn(why, result.stderr)
        self.assertEqual(done, "")

    def test_publishes_and_removes_leftover_builds(self) -> None:
        result, done = publish()
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("upload nightly ", done)
        self.assertIn(f"git push --force origin {SHA}:refs/tags/nightly\n", done)
        self.assertIn("delete build-0 --cleanup-tag", done)
        self.assertNotIn("delete mac-1", done)
        self.assertNotIn("delete nightly", done)

    def test_publishes_a_tested_draft(self) -> None:
        result, done = publish("tested-draft", is_draft="true", public=["nightly"])
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("delete build-1 --yes\n", done)

    def test_refuses_a_commit_without_checks(self) -> None:
        self.assert_refused("general.yml did not run", runs=[passed("reuse")])

    def test_refuses_failed_and_unfinished_checks(self) -> None:
        runs = [passed(name) for name in CHECKS]
        self.assert_refused("failure", runs=[*runs, passed("nvim-plugin", "failure")])
        self.assert_refused("in_progress", runs=[passed("general", "none", "in_progress"), *runs])

    def test_only_the_newest_run_of_a_workflow_counts(self) -> None:
        runs = [passed(name) for name in CHECKS] + [passed("general", "cancelled"), passed("nightly", "failure")]
        result, _ = publish(runs=runs)
        self.assertEqual(result.returncode, 0, result.stderr)

    def test_refuses_an_untested_draft(self) -> None:
        self.assert_refused("did not pass", "tested-draft", build_run="failure")

    def test_refuses_missing_files(self) -> None:
        self.assert_refused("lacks teamtypev.vsix", assets=ASSETS[:-1])


class NightlyTests(unittest.TestCase):
    def test_rerun_after_partial_upload_reuses_build_release(self) -> None:
        workflow = (
            Path(__file__).resolve().parents[1] / ".github/workflows/nightly.yml"
        ).read_text()
        creation = textwrap.dedent(
            workflow.split("        run: |\n", 1)[1].split("\n  upload-assets:", 1)[0]
        )
        with tempfile.TemporaryDirectory(prefix="teamtypev-nightly-") as directory:
            simulation = r"""
                set -eu
                export GITHUB_RUN_ID=123 GITHUB_SHA=abcdef
                gh() {
                    test "$1" = release
                    test "$3" = build-123
                    case "$2" in
                        view) test -f release ;;
                        create)
                            test ! -f release || return 1
                            touch release
                            echo created >> creations
                            ;;
                        *) return 2 ;;
                    esac
                }
            """
            script = textwrap.dedent(simulation) + creation
            for _ in range(2):
                result = subprocess.run(
                    ["bash", "-c", script],
                    cwd=directory,
                    capture_output=True,
                    text=True,
                    timeout=5,
                    check=False,
                )
                self.assertEqual(result.returncode, 0, result.stderr)
            self.assertEqual(
                (Path(directory) / "creations").read_text(), "created\n"
            )


if __name__ == "__main__":
    unittest.main()
