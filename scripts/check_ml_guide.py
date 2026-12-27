#!/usr/bin/env python3
"""Check the guides, docs/machine-learning.md and docs/civil-engineering.md, against the project.

    python3 scripts/check_ml_guide.py            # links, Lean code, figures (no checker needed)
    python3 scripts/check_ml_guide.py --run      # also run its Python and compare the output
    python3 scripts/check_ml_guide.py --write    # run it and write the output into the guide
    python3 scripts/check_ml_guide.py --guide civil-engineering [...]    # one of them only

- every link to a section, and to a file of the repository, has its target;
- every ``lean`` block is code of the repository: after ``<!-- from FILE -->`` it is in that file,
  otherwise it is a region ``-- [guide: …]`` of the guide's test file, all of them in order;
- the figures of docs/ml-guide and docs/civil-guide are up to date;
- the ``python`` blocks, run one after the other, print the ``text`` block that follows each (a
  block after ``<!-- not run -->`` is left out). This needs the checker: Englib built, or the
  package ``englib-check``, or ``--checker PATH``.
"""

from __future__ import annotations

import argparse
import contextlib
import io
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
#: Each guide: the folder of its figures, and the test file with its Lean code (if it has some).
GUIDES = {"machine-learning": ("ml-guide", "Tests/MLGuide.lean"),
          "civil-engineering": ("civil-guide", None),
          "mechanics": ("mechanics-guide", None)}
DOCS = ROOT / "docs"
BLOCK = re.compile(r"^```(\w+)\n(.*?)^```$", re.M | re.S)


def slug(title: str) -> str:
    """The anchor of a heading, as GitHub and the website build it."""
    return re.sub(r"\s", "-", re.sub(r"[^\w\s-]", "", title.lower()).strip())


def check_links(text: str) -> list[str]:
    prose = BLOCK.sub("", text)
    anchors = {slug(t) for t in re.findall(r"^#+ (.+)$", prose, re.M)}
    bad = []
    for target in re.findall(r"\]\(([^)]+)\)", prose):
        path, _, anchor = target.partition("#")
        if target.startswith("#"):
            if anchor not in anchors:
                bad.append(f"no section {target}")
        elif not re.match(r"[a-z]+:", target):
            if not (DOCS / path).exists():
                bad.append(f"no file {path}")
    return bad


def check_lean(text: str, tests: str | None) -> list[str]:
    test = (ROOT / tests).read_text(encoding="utf-8") if tests else ""
    regions = re.findall(r"^-- \[guide: [^]]+\]\n(.*?)^-- \[end\]$", test, re.M | re.S)
    bad, own = [], []
    for m in re.finditer(r"(?:<!-- from (\S+) -->\n)?^```lean\n(.*?)^```$", text, re.M | re.S):
        if not m[1]:
            own.append(m[2])
            continue
        flat = [re.sub(r"\s+", " ", s).strip()
                for s in ((ROOT / m[1]).read_text(encoding="utf-8"), m[2])]
        if flat[1] not in flat[0]:
            bad.append(f"not in {m[1]}: {m[2].splitlines()[0]}")
    if own != regions:
        bad.append("the Lean code and the regions of its test file differ")
    return bad


def run(guide: Path, text: str, checker: str | None, write: bool) -> list[str]:
    """Run the Python blocks; with ``write``, put their output in the guide."""
    os.environ.setdefault("ENGLIB_HOME", str(ROOT))
    sys.path.insert(0, str(ROOT / "python"))
    if checker:
        from englib_cert import core
        core._installed_checker = lambda: Path(checker)
    proofs = tempfile.TemporaryDirectory(prefix="englib-guide-")    # of englib.proved
    os.environ.update(ENGLIB_PROOFS=proofs.name, ENGLIB_MODE="auto")
    names: dict = {"__name__": "guide"}
    bad, out, last = [], [], 0
    pattern = re.compile(r"(<!-- not run -->\n)?^```python\n(.*?)^```$(?:\n\n```text\n(.*?)^```$)?",
                         re.M | re.S)
    for m in pattern.finditer(text):
        if m[1]:
            continue
        line = text.count("\n", 0, m.start()) + 1
        printed = io.StringIO()
        with contextlib.redirect_stdout(printed):
            exec(compile("\n" * line + m[2], str(guide), "exec"), names)
        if printed.getvalue() != (m[3] or ""):
            bad.append(f"line {line}: the output differs; it is now\n{printed.getvalue()}")
        if m[3] is not None:
            out += [text[last:m.start(3)], printed.getvalue()]
            last = m.end(3)
    if write:
        guide.write_text("".join(out) + text[last:], encoding="utf-8")
        return []
    return bad


def main() -> int:
    ap = argparse.ArgumentParser(description="Check the guides.")
    ap.add_argument("--run", action="store_true")
    ap.add_argument("--write", action="store_true")
    ap.add_argument("--checker")
    ap.add_argument("--guide", choices=sorted(GUIDES))
    args = ap.parse_args()
    if args.guide is None:      # each in a process of its own: the report of a guide is its own
        return max(subprocess.run([sys.executable, __file__, *sys.argv[1:], "--guide", name])
                   .returncode for name in GUIDES)
    folder, tests = GUIDES[args.guide]
    guide = DOCS / f"{args.guide}.md"
    text = guide.read_text(encoding="utf-8")
    bad = check_links(text) + check_lean(text, tests)
    figures = subprocess.run([sys.executable, str(DOCS / folder / "figures.py"), "--check"],
                             capture_output=True, text=True)
    if figures.returncode:
        bad.append((figures.stdout + figures.stderr).strip())
    if args.run or args.write:
        bad += run(guide, text, args.checker, args.write)
    print("\n".join(f"{args.guide} guide: {b}" for b in bad or ["OK"]), flush=True)
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
