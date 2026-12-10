#!/usr/bin/env python3
"""Turn Englib's Lean files into modules of the Lean module system, as Mathlib's are.

    python3 scripts/to_modules.py [FILE.lean ...]     # default: Englib.lean and Englib/**.lean

Each file gets, after its copyright header:

    module

    public import ...          (every import becomes public)

and, after its module docstring `/-! ... -/`, the line

    @[expose] public section

so every declaration is visible to the files that import it, and the bodies of definitions stay
visible too: `decide`, `rfl` and the certificate checkers compute with them. A file that is
already a module is left as it is.
"""

from __future__ import annotations

import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def convert(text: str) -> str | None:
    """The module version of a file, or None when it is already a module."""
    lines = text.split("\n")
    if any(l.strip() == "module" for l in lines[:12]):
        return None
    i = 0
    if lines and lines[0].startswith("/-") and not lines[0].startswith("/-!"):
        while not lines[i].rstrip().endswith("-/"):
            i += 1
        i += 1                                   # first line after the copyright header
    head, rest = lines[:i], lines[i:]
    # the imports (and blank lines between them) come first
    j = 0
    while j < len(rest) and (rest[j].startswith("import ") or rest[j].strip() == ""):
        j += 1
    imports = [l for l in rest[:j] if l.startswith("import ")]
    body = rest[j:]
    out = head + ["module", ""]
    out += ["public " + l for l in imports]
    if imports:
        out.append("")
    # after the module docstring, open a public section with visible bodies
    k = 0
    if body and body[0].startswith("/-!"):
        while not body[k].rstrip().endswith("-/"):
            k += 1
        k += 1
    out += body[:k] + ["", "@[expose] public section"] + body[k:]
    new = "\n".join(out)
    return re.sub(r"\n{3,}", "\n\n", new)


def main() -> None:
    files = [Path(a) for a in sys.argv[1:]] or \
        [ROOT / "Englib.lean"] + sorted((ROOT / "Englib").rglob("*.lean"))
    n = 0
    for f in files:
        new = convert(f.read_text())
        if new is not None:
            f.write_text(new)
            n += 1
    print(f"to_modules: converted {n} of {len(files)} files")


if __name__ == "__main__":
    main()
