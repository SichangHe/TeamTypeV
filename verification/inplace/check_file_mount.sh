#!/bin/sh
# SPDX-FileCopyrightText: 2026 Steven Hé (Sīchàng) <stevensichanghe@gmail.com>
# SPDX-License-Identifier: AGPL-3.0-or-later
# Runs the shared folder with a subfolder on another disk (/dev/shm), then without it. Needs `bwrap`.
# Usage: check_file_mount.sh TEST_BINARY, from `cargo test --lib --no-run`
set -eu
here=$(mktemp -d -p /tmp); there=$(mktemp -d -p /dev/shm)
trap 'rm -rf "$here" "$there"' EXIT
mkdir -p "$here/s/d"; echo one > "$there/f"
run() { MOUNT_DIR=$here/s "$@" --exact files::tests::a_folder_on_another_disk --ignored; }
run bwrap --dev-bind / / --bind "$there" "$here/s/d" "$1"
run "$1"
