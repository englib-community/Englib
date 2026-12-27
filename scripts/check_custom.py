#!/usr/bin/env python3
"""Check custom builds of the checker (scripts/build_checker.py) against the full one.

    lake build englib-check && python3 scripts/check_custom.py

For each list of kinds of `BUILDS`, on every example certificate:

* a kind of the build: the same answer as the full checker, byte for byte, as text; as JSON (with
  `--report`), the same line plus `customBuild`;
* any other kind: refused as not checked, with a message that names the full checker;
* a misspelt kind: the full checker's own "unknown certificate kind".

A certificate that points to other certificates (`requirements`) gets the full checker's answer when
the build has their kinds, and is never accepted when it does not. `build` itself checks that
`--version` lists the kinds asked for. Exit status 1 on any failure.
"""

from __future__ import annotations

import json
import subprocess
import sys
import tempfile
from pathlib import Path

from build_checker import ROOT, build, choose

FULL = ROOT / ".lake" / "build" / "bin" / "englib-check"
EXAMPLES = ROOT / "examples" / "certificates"
#: Kinds that point to other certificates: their answer depends on the kinds of these.
REFERRING = ("requirements", "assurance-case")
#: Kinds and fields of each build. The second leaves out what the examples of `assurance-case`
#: point to; the default kind (`truss-equilibrium`) is in the first only.
BUILDS = [(["few-tests-validation", "onnx-vnnlib-proof", "truss-equilibrium", "requirements",
            "budget"], []),
          (["assurance-case"], ["Civil"])]


def lines(program: Path, flags: list[str], files: list[str]) -> list[str]:
    """What the program prints, one line per file."""
    r = subprocess.run([str(program), *flags, *files], capture_output=True, text=True, cwd=ROOT)
    out = r.stdout.splitlines()
    if len(out) != len(files):
        sys.exit(f"FAIL: {program} {flags}: {len(out)} lines for {len(files)} files\n{r.stderr}")
    return out


def check(kinds: list[str], fields: list[str]) -> list[str]:
    """The problems of the build with these kinds."""
    chosen = choose(kinds, fields)
    program = build(chosen)
    bad = []
    files = [str(f.relative_to(ROOT)) for f in sorted(EXAMPLES.glob("*.json"))]
    kind = {f: json.loads((ROOT / f).read_text()).get("kind", "truss-equilibrium") for f in files}

    def full_answer(f: str) -> bool:
        """The build must answer as the full checker: it has the kind, and those it points to."""
        if kind[f] not in chosen:
            return False
        if kind[f] not in REFERRING:
            return True
        refs = [r.get("ref", "") for k in ("requirements", "elements")
                for e in json.loads((ROOT / f).read_text()).get(k, [])
                for r in e.get("evidence") or [] if r.get("method") == "certificate"]
        return all(kind.get(str((EXAMPLES / r).relative_to(ROOT))) in chosen for r in refs)

    mine = [f for f in files if full_answer(f)]
    partly = [f for f in files if kind[f] in chosen and f not in mine]
    others = [f for f in files if kind[f] not in chosen]
    for a, b in zip(lines(FULL, [], mine), lines(program, [], mine)):
        if a != b:
            bad.append(f"answers differ:\n  full:   {a}\n  custom: {b}")
    for a, b in zip(lines(FULL, ["--report"], mine), lines(program, ["--report"], mine)):
        # the build's own field, and nothing else (the fields of a line are in alphabetical order)
        mark = '"customBuild":' + json.dumps(chosen, separators=(",", ":")) + ","
        if mark not in b or b.replace(mark, "", 1) != a:
            bad.append(f"reports differ:\n  full:   {a}\n  custom: {b}")
    for f, ln in zip(others, lines(program, ["--json"], others)):
        r = json.loads(ln)
        if (r["ok"] or r["kind"] != kind[f] or r["outcome"] != "kind-not-in-build"
                or "does not have the kind" not in r["error"]):
            bad.append(f"a kind left out is not refused as such: {ln}")
    full_ok = [json.loads(ln)["ok"] for ln in lines(FULL, ["--json"], partly)] if partly else []
    for ok, ln in zip(full_ok, lines(program, ["--json"], partly) if partly else []):
        r = json.loads(ln)
        if r["ok"] or (ok and "does not have the kind" not in r["error"]):
            bad.append(f"evidence of a kind left out: {ln}")
    with tempfile.TemporaryDirectory() as tmp:
        wrong = Path(tmp) / "misspelt.json"
        wrong.write_text('{"kind": "few-test-validation"}')
        answers = {lines(p, ["--json"], [str(wrong)])[0] for p in (FULL, program)}
        if len(answers) != 1 or "unknown certificate kind" not in answers.pop():
            bad.append("a misspelt kind is not reported as the full checker does")
    print(f"custom build of {len(chosen)} kinds: {len(mine)} examples answered as by the full "
          f"checker, {len(others)} refused as not checked, {len(partly)} whose evidence is of a "
          f"kind left out; {program.stat().st_size / 1e6:.1f} MB (not stripped)")
    return bad


def main() -> int:
    bad = [p for kinds, fields in BUILDS for p in check(kinds, fields)]
    for p in bad[:10]:
        print("FAIL:", p)
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
