<!--
SPDX-FileCopyrightText: 2024 blinry <mail@blinry.org>
SPDX-FileCopyrightText: 2024 zormit <nt4u@kpvn.de>

SPDX-License-Identifier: CC-BY-SA-4.0
-->

# VS Code TeamTypeV plugin
(authored by agents unless marked 🧑)

Before a change, read [what every plugin got wrong at least once](../docs/past-problems/changing-a-plugin.md).

## How to run locally

1. `npm install`
2. Open this directory in VS Code, then start debugging with F5.
3. Open a file in a TeamTypeV-enabled directory to launch the plugin.

## How to run locally without "host"

1. `npm install`
2. `npm run watch`
3. Within VS Code, run "Developer: Install Extension from Location...", then select this directory.

## How to test

- `npm run compile`, then `node verification/NAME.cjs` for each harness there
    - `real-daemon.cjs` needs `TEAMTYPEV_BIN`, a built `teamtypev`
- `vscode-live.cjs`: the built plugin in a real VS Code, with the real daemon and a second person
    - needs `TEAMTYPEV_BIN` and `VSCODE_BIN` (VS Code's main executable, not `bin/code`, which exits at once); runs headless without a display
    - needs the network: the two daemons find each other through Iroh's servers
    - not run on each push, as it needs a VS Code download and that network: the workflow "VS Code in a real window" runs it by hand

## How to release on the Visual Studio Marketplace and Open VSX

1. Bump the version in `package.json` and `package-lock.json`
    - Use an odd minor number (e.g. 0.3.0) for a pre-release version.
2. Run `vsce publish`.
    - Use `--pre-release` for a pre-release version.
3. Run `npx ovsx publish --pat <token>` (or provide the token via `OVSX_PAT`).
    - Use `--pre-release` for a pre-release version.
