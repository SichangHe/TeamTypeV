#!/usr/bin/env bash
# SPDX-FileCopyrightText: 2026 Sichang He
#
# SPDX-License-Identifier: CC0-1.0
#
# Moves the files of the release $1 (`build-RUN_ID`) to the release `nightly`; for `nightly.yml`.
# With `tested-draft` as $2, the run that built the draft must have passed as a whole.
set -euo pipefail
build=$1
tools=$(dirname -- "$0")

read -r is_draft sha < <(gh release view "$build" --json isDraft,targetCommitish --jq '"\(.isDraft) \(.targetCommitish)"')
if ! [[ $sha =~ ^[0-9a-f]{40}$ ]]; then
    echo "$build does not say which commit it was built from: $sha" >&2
    exit 1
fi
if [ "${2:-}" = tested-draft ]; then
    conclusion=$(gh api "repos/$GITHUB_REPOSITORY/actions/runs/${build#build-}" --jq .conclusion)
    if [ "$conclusion" != success ]; then
        echo "The run that built $build did not pass: $conclusion" >&2
        exit 1
    fi
fi
"$tools/checks_passed.sh" "$sha"

assets=$(mktemp -d)
gh release download "$build" --dir "$assets"
for asset in teamtypev-x86_64-linux-static.tar.gz teamtypev-aarch64-linux-static.tar.gz \
    teamtypev-universal-apple-darwin.tar.gz teamtypev-nvim.tar.gz teamtypev.el teamtypev.vsix; do
    if [ ! -f "$assets/$asset" ]; then
        echo "$build lacks $asset" >&2
        exit 1
    fi
done
if ! gh release view nightly >/dev/null 2>&1; then
    gh release create nightly --prerelease --target "$sha" --title "Nightly" --notes "Built from $sha."
fi
gh release upload nightly "$assets"/* --clobber
git push --force origin "$sha:refs/tags/nightly"
gh release edit nightly --title "Nightly ($GITHUB_REF_NAME)" --notes "Built from $sha."

# A draft has no tag.
if [ "$is_draft" = true ]; then
    gh release delete "$build" --yes
else
    gh release delete "$build" --cleanup-tag --yes
fi
# Public `build-…` releases are left by runs that failed or were cancelled; only 1 run publishes at a time.
gh release list --limit 100 --json tagName,isDraft --jq '.[] | select(.isDraft | not) | .tagName' |
    while read -r leftover; do
        if [[ $leftover == build-* && $leftover != "$build" ]]; then
            gh release delete "$leftover" --cleanup-tag --yes
        fi
    done
