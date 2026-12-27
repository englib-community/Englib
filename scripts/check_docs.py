#!/usr/bin/env python3
"""Check the general documents: README, docs/*.md, and the README files of the packages.

    python3 scripts/check_docs.py            # links, sections, figures (no checker needed)
    python3 scripts/check_docs.py --run      # also run their Python and compare the output
    python3 scripts/check_docs.py --write    # run it and write the output into the documents

- every link to a file of the repository, and to a section of a Markdown file, has its target;
- the figures of docs/figures are up to date;
- the ``python`` blocks of the documents in RUN, one after the other, print the ``text`` block
  that follows each. A block after ``<!-- not run -->`` is left out. This needs numpy, scipy and
  the checker, as for the guides (scripts/check_ml_guide.py, whose runner this script uses).
"""

from __future__ import annotations

import argparse
import re
import subprocess
import sys
from pathlib import Path

from check_ml_guide import BLOCK, ROOT, run, slug

#: The documents whose Python is run.
RUN = ("README.md", "docs/daily-usage.md", "docs/research-vv.md")
PAGES = sorted({*ROOT.glob("*.md"), *(ROOT / "docs").glob("*.md"), ROOT / "python/README.md",
                ROOT / "python/checker/README.md", ROOT / "examples/README.md",
                *(ROOT / "packages").rglob("README.md")} - {ROOT / "CHANGELOG.md"})
LINK = re.compile(r"\]\(([^)\s]+)\)")


def sections(page: Path) -> set[str]:
    """The anchors of a page: a title that comes again gets -1, -2, ..."""
    seen: dict[str, int] = {}
    out = set()
    prose = BLOCK.sub("", page.read_text(encoding="utf-8"))
    for title in re.findall(r"^#+ (.+)$", prose, re.M):
        title = re.sub(r"\[([^]]*)\]\([^)]*\)", r"\1", title)
        name = slug(title)
        n = seen.get(name, 0)
        seen[name] = n + 1
        out.add(f"{name}-{n}" if n else name)
    return out


def check_links(page: Path, anchors: dict[Path, set[str]]) -> list[str]:
    bad = []
    for target in LINK.findall(BLOCK.sub("", page.read_text(encoding="utf-8"))):
        if re.match(r"[a-z]+:", target):
            continue
        path, _, anchor = target.partition("#")
        goal = (page.parent / path).resolve() if path else page
        if not goal.exists():
            bad.append(f"no file {path}")
        elif anchor and goal.suffix == ".md":
            if anchor not in anchors.setdefault(goal, sections(goal)):
                bad.append(f"no section {target}")
    return bad


def main() -> int:
    ap = argparse.ArgumentParser(description="Check the general documents.")
    ap.add_argument("--run", action="store_true")
    ap.add_argument("--write", action="store_true")
    ap.add_argument("--checker")
    ap.add_argument("--only", choices=RUN, help="run the Python of this document only")
    args = ap.parse_args()
    if args.only:
        page = ROOT / args.only
        bad = run(page, page.read_text(encoding="utf-8"), args.checker, args.write)
        print("\n".join(f"{args.only}: {b}" for b in bad or ["OK"]), flush=True)
        return 1 if bad else 0
    bad, anchors = [], {}
    for page in PAGES:
        bad += [f"{page.relative_to(ROOT)}: {b}" for b in check_links(page, anchors)]
    figures = subprocess.run([sys.executable, str(ROOT / "docs/figures/figures.py"), "--check"],
                             capture_output=True, text=True)
    if figures.returncode:
        bad.append("docs/figures: " + (figures.stdout + figures.stderr).strip())
    print("\n".join(f"docs: {b}" for b in bad) or f"docs: OK ({len(PAGES)} documents)", flush=True)
    failed = bool(bad)
    if args.run or args.write:      # each in a process of its own: the reports stay apart
        for name in RUN:
            failed |= subprocess.run([sys.executable, __file__, *sys.argv[1:], "--only",
                                      name]).returncode != 0
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
