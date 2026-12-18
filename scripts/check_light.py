#!/usr/bin/env python3
"""Check the native checker (`englib-check`, CheckCert.lean): small, and the same answers.

    lake build englib-check && python3 scripts/check_light.py

1. Its size, stripped and compressed, is printed, and must stay under `MAX_STRIPPED_MB`; it must
   contain no code of Mathlib or of Lean's elaborator (that would mean that a run-time module
   imports them; `scripts/light.py` says which).
2. On every example certificate, its `--json` output must be that of the same code run in Lean's
   interpreter (`scripts/englib-check`), line for line. Its time and peak memory are printed.

Exit status 1 on any failure.
"""

from __future__ import annotations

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
BIN = ROOT / ".lake" / "build" / "bin" / "englib-check"
#: Largest size of the stripped program, in MB. With Mathlib and the Lean compiler it was about
#: 110 MB; it holds neither now. Raise it only with a reason.
MAX_STRIPPED_MB = 32
#: Symbols that must not be in the program (Lean's elaborator, Mathlib).
FORBIDDEN = re.compile(r"\bl_Lean_Elab_|\bl_Mathlib_|\binitialize_Mathlib")


def main() -> int:
    bad = 0
    files = [str(f.relative_to(ROOT))
             for f in sorted((ROOT / "examples" / "certificates").glob("*.json"))]
    print(f"{len(files)} example certificates")
    t = time.perf_counter()
    native = subprocess.run([str(BIN), "--json", *files], capture_output=True, text=True, cwd=ROOT)
    dt = time.perf_counter() - t
    peak = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss / 1024
    print(f"native: {dt:.2f} s, peak memory {peak:.0f} MB")
    with tempfile.TemporaryDirectory() as tmp:
        stripped = Path(tmp) / "englib-check"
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
    interp = subprocess.run([str(ROOT / "scripts" / "englib-check"), "--json", *files],
                            capture_output=True, text=True, cwd=ROOT)
    if native.stdout != interp.stdout or native.returncode != interp.returncode:
        a, b = interp.stdout.splitlines(), native.stdout.splitlines()
        diffs = [(x, y) for x, y in zip(a, b) if x != y]
        print(f"FAIL: the outputs differ ({len(a)} and {len(b)} lines, exit {interp.returncode} "
              f"and {native.returncode})")
        for x, y in diffs[:5]:
            print(f"  interpreter: {x}\n  native:      {y}")
        bad += 1
    else:
        print("same output as the interpreter")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
