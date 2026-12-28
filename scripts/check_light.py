#!/usr/bin/env python3
"""Check the native checker (`englib-check`, CheckCert.lean): small, and the same answers.

    python3 scripts/build_checker.py && python3 scripts/check_light.py

1. Its size, stripped and compressed, is printed, and must stay under `MAX_STRIPPED_MB`; it must
   contain no code of Mathlib or of Lean's elaborator (that would mean that a run-time module
   imports them; `scripts/light.py` says which).
2. On every example certificate, its `--json` output must be that of the same code run in Lean's
   interpreter (`scripts/englib-check`), line for line. Its time and peak memory are printed.

3. On the valid examples: a certificate that proves bad news (a verdict that `docs/verdicts.json`
   classes as bad, or the field `badNews`) is a line `WARN`, never `OK`; the exit status is 0, with a
   line on standard error, and 1 with `--strict`. It is 0 with `--strict` without such a certificate.

Exit status 1 on any failure.
"""

from __future__ import annotations

import json
import lzma
import os
import re
import resource
import shutil
import subprocess
import sys
import tempfile
import time
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
BIN = ROOT / ".lake" / "build" / "bin" / "englib-check"
#: Largest size of the stripped program, in MB. With Mathlib and the Lean compiler it was about
#: 110 MB; it holds neither now. Raise it only with a reason.
MAX_STRIPPED_MB = 25
#: Symbols that must not be in the program (Lean's elaborator, Mathlib, an unused SAT solver).
FORBIDDEN = re.compile(r"\bl_Lean_Elab_|\bl_Mathlib_|\binitialize_Mathlib|CaDiCaL8Internal")


def bad_news(tmp: str) -> list[str]:
    """What is wrong with the way the program reports bad news. `tmp`: an empty folder."""
    bad = set(json.loads((ROOT / "docs" / "verdicts.json").read_text(encoding="utf-8"))["bad"])
    files = [str(f.relative_to(ROOT))
             for f in sorted((ROOT / "examples" / "certificates").glob("valid_*.json"))]

    def run(*args: str) -> subprocess.CompletedProcess:
        return subprocess.run([str(BIN), *args], capture_output=True, text=True, cwd=ROOT)

    text, answers = run(*files), run("--json", "--strict", *files)
    rows = [json.loads(ln) for ln in answers.stdout.splitlines()]
    warned = {f for f, ln in zip(files, text.stdout.splitlines()) if ln.startswith("WARN ")}
    problems = [f"{r['file']}: {r.get('verdict')} without badNews" for r in rows
                if r.get("verdict") in bad and "badNews" not in r]
    if warned != {r["file"] for r in rows if "badNews" in r}:
        problems.append("the lines WARN and the field badNews disagree")
    if not warned or [text.returncode, answers.returncode] != [0, 1]:
        problems.append(f"exit status {text.returncode}, with --strict {answers.returncode}")
    # intervals such as [2, 3) mix the two sorts of brackets
    problems += [f"{r['file']}: the brackets of its summary do not match" for r in rows
                 if sum(r["summary"].count(c) for c in "([") !=
                 sum(r["summary"].count(c) for c in ")]")]
    if "--strict" not in text.stderr:
        problems.append("no line on standard error names --strict")
    fine = next(f for f in files if f not in warned)
    if run("--strict", fine).returncode or run("--strict", fine).stderr:
        problems.append(f"--strict fails on {fine}")
    # verdicts that are bad news in some cases only, and a certificate whose evidence is bad news
    sys.path.insert(0, str(ROOT / "python"))
    from englib_cert import cash_flow_certificate, covering_certificate, experiment_certificate
    evidence = os.path.relpath(ROOT / "examples" / "certificates" / "valid_single_points.json", tmp)
    two = {"a": ["0", "1"], "b": ["0", "1"]}
    cases = {
        "cash flow": cash_flow_certificate([-100, 10], discount_rate=Fraction(1, 10)),
        "covering": covering_certificate(two, [["0", "0"], ["1", "1"], ["0", "1"]],
                                         allow_gaps=True),
        "experiment": experiment_certificate(["a", "b"], [[-1, -1], [1, 1]], require=False),
        "evidence": {"kind": "requirements", "requirements": [
            {"id": "R1", "text": "no single point of failure",
             "evidence": [{"method": "certificate", "ref": evidence}]}]},
    }
    for name, cert in cases.items():
        path = Path(tmp) / "bad.json"
        path.write_text(json.dumps(cert))
        r = run("--json", "--strict", str(path))
        if r.returncode != 1 or not json.loads(r.stdout)["ok"] or "badNews" not in r.stdout:
            problems.append(f"{name}: not reported as bad news: {r.stdout}")
    print(f"bad news: {len(warned)} valid examples, {len(cases)} other cases")
    return problems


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
        print(f"FAIL: code of Mathlib, of Lean's elaborator or of CaDiCaL in the program: {found[:5]}; "
              "was it built with scripts/build_checker.py?")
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
    with tempfile.TemporaryDirectory() as tmp:
        for problem in bad_news(tmp):
            print("FAIL:", problem)
            bad += 1
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
