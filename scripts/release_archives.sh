#!/usr/bin/env bash
# Downloads the native checker archives of a published GitHub release, with their .sha256 files:
#   scripts/release_archives.sh VERSION DIR
# (packages/stage.py checks each archive against its SHA-256). A draft release has no public
# download: publish it first. With CHECKER_RUN set to the id of a run of
# .github/workflows/checker.yml, the archives come from that run's artifacts instead (to test the
# packages before a release; needs gh and GH_TOKEN). Used by .github/workflows/npm.yml,
# crates.yml and maven.yml.
# The .zip archives (from release 0.9.6, for MATLAB) are optional. A platform missing there (a
# release older than its build) is skipped with a note; the
# packages then leave it out (packages/stage.py), and none must be missing for linux-x86_64.
set -euo pipefail
version="$1"
dir="$2"
repo="${GITHUB_REPOSITORY:-englib-community/Englib}"
platforms="linux-x86_64 linux-aarch64 macos-arm64 windows-x86_64"
mkdir -p "$dir"
if [ -n "${CHECKER_RUN:-}" ]; then
  tmp="$dir/.run"
  gh run download "$CHECKER_RUN" --repo "$repo" --pattern 'checker-*' --dir "$tmp"
  for platform in $platforms; do
    for name in "englib-check-$version-$platform.tar.xz" "englib-check-$version-$platform.zip"; do
      for f in "$name" "$name.sha256"; do
        found=$(find "$tmp" -name "$f" | head -1)
        if [ -n "$found" ]; then mv "$found" "$dir/$f"
        else echo "note: no $f in run $CHECKER_RUN"; fi
      done
    done
  done
  rm -r "$tmp"
else
  for platform in $platforms; do
    for name in "englib-check-$version-$platform.tar.xz" "englib-check-$version-$platform.zip"; do
      for f in "$name" "$name.sha256"; do
        curl -fsSL --retry 5 --retry-all-errors --retry-delay 20 -o "$dir/$f" \
          "https://github.com/$repo/releases/download/v$version/$f" ||
          { echo "note: no $f in the published release v$version"; rm -f "$dir/$f"; }
      done
    done
  done
fi
ls -l "$dir"
[ -f "$dir/englib-check-$version-linux-x86_64.tar.xz" ] ||
  { echo "no archive for linux-x86_64: wrong version, or a draft release?" >&2; exit 1; }
