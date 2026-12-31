<!--
SPDX-FileCopyrightText: 2026 blinry <mail@blinry.org>
SPDX-FileCopyrightText: 2026 zormit <nt4u@kpvn.de>
SPDX-FileCopyrightText: 2026 Caleb Maclennan <caleb@alerque.com>

SPDX-License-Identifier: CC-BY-SA-4.0
-->

# Contributing
(authored by agents unless marked 🧑)

We're happy you want to contribute to TeamTypeV!

## Finding your way

- `crates/teamtype`: the `teamtypev` program, that is the daemon and the command line
- `crates/file-lease`: whether a program has a file open to write; the only unsafe code
- `nvim-plugin`, `vscode-plugin`, `emacs-plugin`: the editor plugins
- `book`: the user documentation; `crates/teamtype/src/guide` holds the pages that `teamtypev guide` prints
- `docs`: [how the program is built and why](docs/README.md)
- `verification`: [proofs, and tests with real daemons and editors](verification/README.md)

To support another editor, read [how a plugin talks to the daemon](book/src/editor-plugin-dev-guide.md).

Before you change something, read the past problems with [the program](docs/past-problems/changing-the-program.md) or [a plugin](docs/past-problems/changing-a-plugin.md). It takes two minutes.

## Testing

Before a commit, run `cargo fmt --all -- --check`, `cargo clippy --all-targets --all-features`, `cargo clippy -p e2e-tests --test fuzzer`, and the tests of what you changed, for example `cargo test -p teamtypev`. [Feature tests](verification/feature-tests.md) lists the rest, including what the editor plugins need. GitHub runs most of them on each push to `main`.

## Compiling the daemon from source

You will need Rust's `cargo` tool, installed with [rustup](https://rustup.rs): it then takes the version in `rust-toolchain.toml`, which GitHub's workflows use too, so that your Clippy and GitHub's agree.

Raise that version by hand, in a commit of its own, when a new Rust is out and you want it: change `channel`, run Clippy as above, fix the new lints, and run `python3 -I verification/correspondence/corr.py check --repo .` (moved lines need `corr.py update`). The proofs have their own version, in `.github/workflows/proofs.yml`.

1. Clone this repository.
2. Enter the cloned directory and run

    ```bash
    cargo build --locked --release
    ```

3. This will create a binary called `target/release/teamtypev`, that needs to be added/moved to your shell's `$PATH`.

## REUSE policy

We are following the [REUSE](https://reuse.software) standard for licensing our codebase.

If you have made "significant" contributions (up to your and our [discretion](https://reuse.software/faq/#when-copyright)), we would ask you to add yourself to the REUSE header of the changed files.

We will do this until the number of contributors grow too large and then switch to a [new format](https://reuse.software/faq/#many-copyright-statements).

## A separate project

TeamTypeV is a project of its own. Its changes, many of them made with agents, stay in this repository.

## Committing

When committing changes to Git, commit messages should follow the [conventional commits](https://www.conventionalcommits.org/en/v1.0.0/) pattern.
Commits of type `feat:`, `fix:`, and `perf:` will become part of the changelog draft during the release process.
Commits of type `chore:`, `ci:`, `docs:`, `style:`, `refactor:`, and `test:` are filtered out unless they are marked as breaking changes.
If in doubt about what type best applies, the most likely culprit is trying to mix multiple types of work and should be split into multiple commits.

Note that the commit type `fix:` should only be applied to commits that fix a bug *in an existing tagged release*.
If the bug being fixed is only on the default branch but not yet released, `chore:` is suitable to not generate irrelevant changelog entries.
If the bug being fixed is only in an un-merged branch, just amend the commit that introduced the bug to the development cycle.
Likewise follow up work on something already called out since the last release as a new feature via `feat:` should just be `chore:` or similar.
