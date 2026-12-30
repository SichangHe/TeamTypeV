#!/usr/bin/env bash
# SPDX-FileCopyrightText: 2026 Sichang He
#
# SPDX-License-Identifier: CC0-1.0
#
# Fails unless GitHub's checks of the pushed commit $1 passed; for the publishing workflows.
# A commit with `[skip ci]` has none, so those that run on every push must be there.
set -euo pipefail
sha=$1

runs=$(gh api --paginate "repos/$GITHUB_REPOSITORY/actions/runs?head_sha=$sha&event=push&per_page=100" \
    --jq '.workflow_runs[] | [.path, .status, .conclusion // "none"] | @tsv')
# Newest first: of each workflow only the newest run counts. The publishing ones check nothing.
latest=$(awk -F'\t' '{ sub(/@.*/, "", $1) } $1 !~ /\/(nightly|release)\.yml$/ && !seen[$1]++' <<<"$runs")

failed=0
for workflow in general whole-product proofs reuse; do
    if ! grep -q "^\.github/workflows/$workflow\.yml"$'\t' <<<"$latest"; then
        echo "$workflow.yml did not run on $sha" >&2
        failed=1
    fi
done
while IFS=$'\t' read -r workflow status conclusion; do
    case "$status $conclusion" in
    ' ' | 'completed success' | 'completed skipped') ;;
    *)
        echo "$workflow on $sha: $status, $conclusion" >&2
        failed=1
        ;;
    esac
done <<<"$latest"
if [ "$failed" = 1 ]; then
    echo "Publish a commit of main whose checks all passed." >&2
    exit 1
fi
