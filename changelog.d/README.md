# Changelog fragments

Each change adds its own file here instead of editing `CHANGELOG.md`, so that separate teams never
edit the same lines: `changelog.d/<short-name>.md`, holding one or more Markdown bullets written as
they should appear in the changelog (lead with what changed for the user; name the certificate
kind or module).

At a release, `python3 scripts/changelog.py --release X.Y.Z` moves every fragment, sorted by
name, into a new `## [X.Y.Z] - date` section of `CHANGELOG.md` (with what was under
`[Unreleased]`) and deletes them. `python3 scripts/changelog.py` alone prints the pending notes.
