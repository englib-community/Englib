#!/usr/bin/env bash
# Downloads the native checker archives of a published GitHub release, with their .sha256 files:
#   scripts/release_archives.sh VERSION DIR
# (packages/stage.py checks each archive against its SHA-256). A draft release has no public
# download: publish it first. Used by .github/workflows/npm.yml and crates.yml.
set -euo pipefail
version="$1"
dir="$2"
repo="${GITHUB_REPOSITORY:-englib-community/Englib}"
mkdir -p "$dir"
for platform in linux-x86_64 linux-aarch64 macos-arm64; do
  name="englib-check-$version-$platform.tar.xz"
  for f in "$name" "$name.sha256"; do
    curl -fsSL --retry 5 --retry-all-errors --retry-delay 20 -o "$dir/$f" \
      "https://github.com/$repo/releases/download/v$version/$f" ||
      { echo "no $f in the published release v$version (still a draft?)" >&2; exit 1; }
  done
done
ls -l "$dir"
