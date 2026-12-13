#!/usr/bin/env python3
"""Changelog fragments: one file per change in changelog.d/, assembled at a release.

    python3 scripts/changelog.py                     # print the pending notes
    python3 scripts/changelog.py --release 0.8.0     # move them into CHANGELOG.md, dated today

At a release, the entries under "## [Unreleased]" and every fragment (sorted by file name) become
the section "## [X.Y.Z] - YYYY-MM-DD", an empty "## [Unreleased]" stays above it, and the
fragments are deleted. See changelog.d/README.md.
"""

from __future__ import annotations

import datetime
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
FRAGMENTS = ROOT / "changelog.d"
CHANGELOG = ROOT / "CHANGELOG.md"


def fragments() -> list[Path]:
    """The pending fragments, by name."""
    return sorted(p for p in FRAGMENTS.glob("*.md") if p.name != "README.md")


def pending() -> str:
    """The text of every fragment, one after the other."""
    return "".join(p.read_text(encoding="utf-8").strip() + "\n" for p in fragments())


def main() -> int:
    if "--release" not in sys.argv:
        print(pending() or "changelog: no pending fragments")
        return 0
    version = sys.argv[sys.argv.index("--release") + 1]
    if not re.fullmatch(r"\d+\.\d+\.\d+", version):
        sys.exit(f"changelog: {version!r} is not X.Y.Z")
    text = CHANGELOG.read_text(encoding="utf-8")
    head, rest = text.split("## [Unreleased]\n", 1)
    nxt = re.search(r"^## \[", rest, re.M)
    unreleased, older = (rest[:nxt.start()], rest[nxt.start():]) if nxt else (rest, "")
    body = (unreleased.strip() + "\n" + pending()).strip()
    if not body:
        sys.exit("changelog: nothing to release")
    date = datetime.date.today().isoformat()
    CHANGELOG.write_text(f"{head}## [Unreleased]\n\n## [{version}] - {date}\n\n{body}\n\n{older}",
                         encoding="utf-8")
    for p in fragments():
        p.unlink()
    print(f"changelog: released {version}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
