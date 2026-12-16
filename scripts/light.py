#!/usr/bin/env python3
"""Which Englib modules are light: their import closure has only `Init`, `Std` and Englib modules
that are light themselves (no Mathlib, no `Lean`), so a program built from them is small.

A `meta import` is not followed: it runs when a module is compiled, and is not part of the
program (`Englib.Run.Deriving` is imported this way). The command-line checker's run-time code
must be light (CLAUDE.md, "Light and fast").

    python3 scripts/light.py MODULE ...   # says why each module is not light, if it is not
"""

from __future__ import annotations

import functools
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
IMPORT = re.compile(r"^(?:public\s+)?(meta\s+)?import\s+([\w.]+)", re.M)
#: Packages a light module may import.
ALLOWED = ("Init", "Std")


def imports(module: str) -> list[str]:
    """The modules `module` imports, `meta import`s left out (Englib modules only are read)."""
    path = ROOT.joinpath(*module.split(".")).with_suffix(".lean")
    text = path.read_text(encoding="utf-8")
    return [m for meta, m in IMPORT.findall(text) if not meta]


@functools.cache
def heavy_reason(module: str) -> str | None:
    """`None` when `module` is light, otherwise the chain of imports that makes it heavy."""
    top = module.split(".")[0]
    if top in ALLOWED:
        return None
    if top != "Englib":
        return module
    for m in imports(module):
        why = heavy_reason(m)
        if why:
            return f"{m} ({why})" if m != why else m
    return None


def main() -> int:
    bad = 0
    for m in sys.argv[1:]:
        why = heavy_reason(m)
        print(f"{m}: " + ("light" if why is None else f"not light, through {why}"))
        bad += why is not None
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
