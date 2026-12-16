#!/usr/bin/env python3
"""Check the light checker (`englib-check-light`, CheckLight.lean): small, and the same answers.

    lake build englib-check-light && python3 scripts/check_light.py

1. Its size, stripped and compressed, is printed, and must stay under `MAX_STRIPPED_MB`; it must
   contain no code of Mathlib or of Lean's elaborator (that would mean that a run-time module
   imports them; `scripts/light.py` says which).
2. On every example certificate of its kinds (`Englib/Cert/Registry/Light.lean`), its `--json`
   output must be the full checker's (`scripts/englib-check`), line for line. Its time and peak
   memory are printed.

Exit status 1 on any failure.
"""

from __future__ import annotations

import json
import lzma
import re
import resource
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
BIN = ROOT / ".lake" / "build" / "bin" / "englib-check-light"
#: Largest size of the stripped program, in MB. The full program is about 110 MB; the light one
#: holds the same code without Mathlib and the Lean compiler. Raise it only with a reason.
MAX_STRIPPED_MB = 32
#: Symbols that must not be in the program (Lean's elaborator, Mathlib).
FORBIDDEN = re.compile(r"\bl_Lean_Elab_|\bl_Mathlib_|\binitialize_Mathlib")


def light_kinds() -> set[str]:
    """The kinds of the checker modules listed in the light registry."""
    reg = (ROOT / "Englib" / "Cert" / "Registry" / "Light.lean").read_text(encoding="utf-8")
    kinds: set[str] = set()
    for mod in re.findall(r"^public import (Englib\.Cert\.[\w.]+)$", reg, re.M):
        if mod == "Englib.Cert.Basic":
            continue
        text = ROOT.joinpath(*mod.split(".")).with_suffix(".lean").read_text(encoding="utf-8")
        kinds |= set(re.findall(r'\{ kind := "([\w-]+)"', text))
    return kinds


def main() -> int:
    bad = 0
    kinds = light_kinds()
    files = []
    for f in sorted((ROOT / "examples" / "certificates").glob("*.json")):
        try:
            k = json.loads(f.read_text(encoding="utf-8")).get("kind", "truss-equilibrium")
        except (json.JSONDecodeError, AttributeError):
            continue
        if k in kinds:
            files.append(str(f.relative_to(ROOT)))
    print(f"{len(kinds)} kinds, {len(files)} example certificates")
    t = time.perf_counter()
    light = subprocess.run([str(BIN), "--json", *files], capture_output=True, text=True, cwd=ROOT)
    dt = time.perf_counter() - t
    peak = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss / 1024
    print(f"light: {dt:.2f} s, peak memory {peak:.0f} MB")
    with tempfile.TemporaryDirectory() as tmp:
        stripped = Path(tmp) / "englib-check-light"
        shutil.copy(BIN, stripped)
        subprocess.run(["strip", str(stripped)], check=True)
        size = stripped.stat().st_size
        xz = len(lzma.compress(stripped.read_bytes(), preset=9))
        print(f"size: {size / 1e6:.1f} MB stripped, {xz / 1e6:.1f} MB compressed (xz)")
        if size > MAX_STRIPPED_MB * 1e6:
            print(f"FAIL: above {MAX_STRIPPED_MB} MB")
            bad += 1
    syms = subprocess.run(["nm", str(BIN)], capture_output=True, text=True).stdout
    found = sorted({m.group(0) for m in FORBIDDEN.finditer(syms)})
    if found:
        print(f"FAIL: code of Mathlib or of Lean's elaborator in the program: {found[:5]}")
        bad += 1
    full = subprocess.run([str(ROOT / "scripts" / "englib-check"), "--json", *files],
                          capture_output=True, text=True, cwd=ROOT)
    if light.stdout != full.stdout or light.returncode != full.returncode:
        a, b = full.stdout.splitlines(), light.stdout.splitlines()
        diffs = [(x, y) for x, y in zip(a, b) if x != y]
        print(f"FAIL: the outputs differ ({len(a)} and {len(b)} lines, exit {full.returncode} "
              f"and {light.returncode})")
        for x, y in diffs[:5]:
            print(f"  full:  {x}\n  light: {y}")
        bad += 1
    else:
        print("same output as the full checker")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
