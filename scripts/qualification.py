#!/usr/bin/env python3
"""Evidence for the qualification of englib-check as a verification tool.

    python3 scripts/qualification.py --checker PATH [--out DIR] [--compare OLD.json]

`englib-check` can only fail to detect an error: it produces nothing that goes into a product.
Standards for the qualification of such tools (see docs/qualification.md) ask, among other things,
for tests of the tool against its operational requirements, run in an environment that represents
the one of use, and for the identity of the exact tool that was tested. This script produces that
evidence in the environment where you run it:

* the identity of the tool: its version (from `--version`), the SHA-256 of the program, the
  platform, and the version of Python;
* the **tool-level tests** (TR-1 to TR-12 of docs/qualification.md): exit statuses, refusal of
  a misspelt field, of an unknown kind and of malformed JSON, the identity fields of `--report`
  (the SHA-256 of the file is computed here independently), the same answer twice, the range
  of validity;
* the **requirements-based tests of each kind**: every example in `examples/certificates/`
  (`valid_*` must be accepted, `invalid_*` refused), each linked to its kind, to the claim of
  the kind (from `docs/kinds/`), to the function and the type (the theorems) that a verdict
  rests on, and to the class of `docs/validation.json`;
* the kinds that have no example of one sort: the gaps of the requirements-based tests.

It writes `qualification-report.json` (everything) and `qualification-report.md` (a summary) in
DIR (default: the current folder). With `--compare OLD.json`, it also lists the kinds and the
examples whose answer is not the one of an earlier run, for the qualification of a new version.
The exit status is 1 if a test fails. The report is evidence for an applicant to put in their
own accomplishment summary; it does not say that the tool is qualified.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import platform
import re
import subprocess
import sys
import tempfile
from collections import defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
EXAMPLES = ROOT / "examples" / "certificates"
BATCH = 100
DEFAULT_KIND = "truss-equilibrium"


def sha256(data: bytes) -> str:
    """The SHA-256 of bytes, in hexadecimal."""
    return hashlib.sha256(data).hexdigest()


def run(checker: list[str], *args: str, timeout: int = 900) -> subprocess.CompletedProcess:
    """One run of the checker."""
    return subprocess.run([*checker, *args], capture_output=True, text=True, timeout=timeout)


def claims() -> dict[str, str]:
    """The claim of each kind, from the tables of docs/kinds/."""
    out = {}
    for f in sorted((ROOT / "docs" / "kinds").glob("*.md")):
        for m in re.finditer(r'^\| `"([^"]+)"` \| (.*?) \|$', f.read_text(), re.M):
            out.setdefault(m.group(1), m.group(2))
    return out


def example_kind(path: Path) -> str:
    """The kind of an example file (`truss-equilibrium` when it has none)."""
    try:
        return json.loads(path.read_text()).get("kind", DEFAULT_KIND)
    except (ValueError, AttributeError):
        return "?"


def examples_run(checker: list[str]) -> list[dict]:
    """Runs every example with `--report`; one record each."""
    files = sorted(EXAMPLES.glob("valid_*.json")) + sorted(EXAMPLES.glob("invalid_*.json"))
    records = []
    for i in range(0, len(files), BATCH):
        part = files[i:i + BATCH]
        p = run(checker, "--report", *map(str, part))
        lines = p.stdout.splitlines()
        if p.returncode not in (0, 1) or len(lines) != len(part):
            raise SystemExit(f"englib-check failed on a batch ({p.returncode}): {p.stderr[:500]}")
        for f, line in zip(part, lines):
            o = json.loads(line)
            expect = f.name.startswith("valid_")
            records.append({
                "file": f.name, "kind": o.get("kind") or example_kind(f), "expected": "accepted"
                if expect else "refused", "ok": o["ok"], "verdict": o.get("verdict"),
                "outcome": o.get("outcome"), "badNews": o.get("badNews"),
                "validity": o.get("validity"), "sha256": o.get("sha256"),
                "verifier": o.get("verifier"), "guarantee": o.get("guarantee"),
                "error": None if o["ok"] else str(o.get("error"))[:300],
                "passed": o["ok"] == expect})
    return records


def tool_tests(checker: list[str], version_text: str) -> list[dict]:
    """The tests of the tool itself (TR-1 to TR-12 of docs/qualification.md)."""
    good = EXAMPLES / "valid_braking.json"
    bad = EXAMPLES / "invalid_braking_fast.json"
    out = []

    def add(ident: str, what: str, ok: bool, detail: str = "") -> None:
        out.append({"id": ident, "what": what, "passed": bool(ok), "detail": detail})

    with tempfile.TemporaryDirectory(prefix="englib-qual-") as tmp:
        t = Path(tmp)
        text = json.loads(good.read_text())
        (t / "typo.json").write_text(json.dumps({**text, "speeed": 1}))
        (t / "kind.json").write_text(json.dumps({**text, "kind": "no-such-kind"}))
        (t / "broken.json").write_text('{"kind": "braking", "speed": ')
        (t / "empty.json").write_text("")
        block = {"fields": ["speed", "slowing", "reaction"], "tests": [
            {"speed": 8, "slowing": 4, "reaction": 1}, {"speed": 25, "slowing": 6, "reaction": 2}]}
        (t / "outside.json").write_text(json.dumps(
            {**text, "speed": 28, "distance": 150, "validity": block}))
        (t / "inside.json").write_text(json.dumps({**text, "validity": block}))
        a = run(checker, str(good))
        add("TR-1", "a valid certificate is accepted: exit status 0, line starting OK",
            a.returncode == 0 and a.stdout.startswith("OK"), a.stdout[:80])
        b = run(checker, str(bad))
        add("TR-2", "a certificate whose claim is false is refused: exit status 1, line FAIL",
            b.returncode == 1 and b.stdout.startswith("FAIL"), b.stdout[:80])
        c = run(checker, str(t / "missing.json"))
        add("TR-3", "a file that cannot be read gives exit status 2", c.returncode == 2,
            c.stderr[:80])
        d = run(checker, str(t / "typo.json"))
        add("TR-4", "a misspelt field is refused, naming it", d.returncode == 1
            and "speeed" in d.stdout, d.stdout[:100])
        e = run(checker, str(t / "kind.json"))
        add("TR-5", "an unknown kind is refused", e.returncode == 1 and "unknown" in e.stdout,
            e.stdout[:100])
        f = run(checker, str(t / "broken.json"), str(t / "empty.json"))
        add("TR-6", "malformed or empty JSON is refused, with an answer for each file",
            f.returncode == 1 and len(f.stdout.splitlines()) == 2, f.stdout[:120])
        g = run(checker, "--report", str(good))
        try:
            o = json.loads(g.stdout.splitlines()[0])
        except (ValueError, IndexError):
            o = {}
        add("TR-7", "--report gives the SHA-256 of the file (computed here independently)",
            o.get("sha256") == sha256(good.read_bytes()), str(o.get("sha256")))
        add("TR-8", "--report gives the version of the tool, the one that --version gives",
            bool(o.get("englib")) and str(o.get("englib")) in version_text,
            f"{o.get('englib')} / {version_text}")
        add("TR-9", "--report names the function and the type that the verdict rests on",
            bool(o.get("verifier")) and bool(o.get("guarantee")),
            f"{o.get('verifier')} {o.get('guarantee')}")
        h1, h2 = run(checker, "--report", str(good), str(bad)), run(
            checker, "--report", str(good), str(bad))
        add("TR-10", "the same files give the same answers twice", h1.stdout == h2.stdout
            and h1.returncode == h2.returncode)
        i = run(checker, str(t / "outside.json"))
        j = run(checker, str(t / "inside.json"))
        add("TR-11", "a value outside the tests of its validity block is refused, one inside is "
            "accepted", i.returncode == 1 and "outside the range" in i.stdout and j.returncode == 0,
            i.stdout[:100])
        k = run(checker)
        add("TR-12", "no argument gives exit status 2 and a help text", k.returncode == 2
            and "usage" in k.stderr, k.stderr[:60])
    return out


def build(checker: list[str]) -> dict:
    """Everything: identity, tool tests, examples by kind."""
    version = run(checker, "--version").stdout.strip()
    program = Path(checker[-1])
    tool = {"version": version, "program": program.name,
            "programSha256": sha256(program.read_bytes()) if program.is_file() else None,
            "platform": platform.platform(), "python": platform.python_version()}
    records = examples_run(checker)
    from schemas import guarantees  # noqa: E402 (needs ROOT/scripts on the path)
    claim, guar = claims(), guarantees()
    classes = json.loads((ROOT / "docs" / "validation.json").read_text())["kinds"]
    kinds = defaultdict(lambda: {"examples": []})
    for r in records:
        kinds[r["kind"]]["examples"].append(r)
    for k, v in kinds.items():
        v["claim"] = claim.get(k)
        v["verifier"], v["guarantee"] = guar.get(k, (None, None))
        v["class"] = classes.get(k, {}).get("class")
        v["valid"] = sum(1 for e in v["examples"] if e["expected"] == "accepted")
        v["invalid"] = len(v["examples"]) - v["valid"]
    tests = tool_tests(checker, version)
    failed = [r for r in records if not r["passed"]]
    return {"tool": tool, "toolTests": tests, "kinds": dict(sorted(kinds.items())),
            "summary": {"examples": len(records), "failed": len(failed),
                        "toolTests": len(tests), "toolTestsFailed": sum(
                            1 for t in tests if not t["passed"]), "kinds": len(kinds),
                        "kindsWithoutValid": sorted(k for k, v in kinds.items() if not v["valid"]),
                        "kindsWithoutInvalid": sorted(
                            k for k, v in kinds.items() if not v["invalid"])}}


def compare(new: dict, old: dict) -> list[str]:
    """The differences between two runs: kinds, examples whose answer changed."""
    out = []
    for k in sorted(set(old["kinds"]) - set(new["kinds"])):
        out.append(f"kind {k}: in the earlier run, not in this one")
    for k in sorted(set(new["kinds"]) - set(old["kinds"])):
        out.append(f"kind {k}: new")
    before = {e["file"]: e for v in old["kinds"].values() for e in v["examples"]}
    for v in new["kinds"].values():
        for e in v["examples"]:
            o = before.get(e["file"])
            if o is None:
                out.append(f"example {e['file']}: new ({'accepted' if e['ok'] else 'refused'})")
            elif (o["ok"], o["verdict"], o["outcome"]) != (e["ok"], e["verdict"], e["outcome"]):
                out.append(f"example {e['file']}: {o['ok']}/{o['verdict']}/{o['outcome']} "
                           f"-> {e['ok']}/{e['verdict']}/{e['outcome']}")
            elif o["sha256"] != e["sha256"]:
                out.append(f"example {e['file']}: the file changed")
    return out


def markdown(r: dict, diff: list[str] | None) -> str:
    """The summary of a run."""
    s, t = r["summary"], r["tool"]
    lines = ["# Qualification evidence for englib-check", "",
             "Produced by `scripts/qualification.py`. This is evidence of what the tool did in "
             "this environment, not a statement that it is qualified.", "",
             "## The tool tested", "", f"* version: `{t['version']}`",
             f"* program: `{t['program']}`, SHA-256 `{t['programSha256']}`",
             f"* platform: {t['platform']}; Python {t['python']}", "",
             "## Results", "",
             f"* tool-level tests: {s['toolTests'] - s['toolTestsFailed']} of {s['toolTests']} "
             "passed",
             f"* requirements-based tests: {s['examples'] - s['failed']} of {s['examples']} "
             f"examples gave the expected answer, over {s['kinds']} kinds", "",
             "| Test | What | Result |", "|---|---|---|"]
    for x in r["toolTests"]:
        lines.append(f"| {x['id']} | {x['what']} | {'passed' if x['passed'] else 'FAILED'} |")
    bad = [e for v in r["kinds"].values() for e in v["examples"] if not e["passed"]]
    lines += ["", "## Examples with an unexpected answer", ""]
    lines += [f"* `{e['file']}` (expected {e['expected']}): "
              f"{e['verdict'] or e['error']}" for e in bad] or ["none"]
    lines += ["", "## Gaps of the requirements-based tests", "",
              f"Kinds without an accepted example ({len(s['kindsWithoutValid'])}): " +
              (", ".join(f"`{k}`" for k in s["kindsWithoutValid"]) or "none"), "",
              f"Kinds without a refused example ({len(s['kindsWithoutInvalid'])}): " +
              (", ".join(f"`{k}`" for k in s["kindsWithoutInvalid"]) or "none")]
    if diff is not None:
        lines += ["", "## Differences from the earlier run", ""] + (
            [f"* {d}" for d in diff] or ["none"])
    lines += ["", "## Kinds", "", "| Kind | Class | Accepted | Refused | Verifier |",
              "|---|---|---|---|---|"]
    for k, v in r["kinds"].items():
        lines.append(f"| `{k}` | {v['class'] or ''} | {v['valid']} | {v['invalid']} | "
                     f"`{v['verifier'] or ''}` |")
    return "\n".join(lines) + "\n"


def main() -> int:
    """Runs the tests and writes the report; 1 if one fails."""
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--checker", required=True, nargs="+", help="the program (and its arguments)")
    ap.add_argument("--out", type=Path, default=Path("."))
    ap.add_argument("--compare", type=Path, help="the JSON report of an earlier run")
    a = ap.parse_args()
    report = build(a.checker)
    diff = compare(report, json.loads(a.compare.read_text())) if a.compare else None
    a.out.mkdir(parents=True, exist_ok=True)
    (a.out / "qualification-report.json").write_text(json.dumps(report, indent=1) + "\n")
    (a.out / "qualification-report.md").write_text(markdown(report, diff))
    s = report["summary"]
    print(f"{s['toolTests'] - s['toolTestsFailed']}/{s['toolTests']} tool tests, "
          f"{s['examples'] - s['failed']}/{s['examples']} examples, {s['kinds']} kinds; "
          f"report in {a.out}")
    return 1 if s["failed"] or s["toolTestsFailed"] else 0


if __name__ == "__main__":
    sys.exit(main())
