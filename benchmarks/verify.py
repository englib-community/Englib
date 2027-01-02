#!/usr/bin/env python3
"""Check proofs for the tasks of benchmarks/englib-bench-v1.

    python3 benchmarks/verify.py DIR            # DIR holds one file ID.lean per task tried
    python3 benchmarks/verify.py DIR -o r.json  # also write the report

A file passes when it is the task's statement with `sorry` replaced by a proof, Lean compiles it
without an error, and the theorem uses only Lean's three standard axioms. Run it after
`lake exe cache get && lake build Englib`.

A Lean file can run code while it is compiled. The words refused below are a filter against
accidents and easy cheating, not a sandbox: run proofs you do not trust in a container.
"""

from __future__ import annotations

import argparse
import json
import re
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
TASKS = Path(__file__).resolve().parent / "englib-bench-v1" / "tasks.jsonl"
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
REFUSED = ["sorry", "admit", "native_decide", "axiom", "run_cmd", "run_tac", "run_elab", "elab",
           "macro", "macro_rules", "syntax", "notation", "initialize", "unsafe", "implemented_by",
           "extern", "debug.skipKernelTC", "#eval", "import"]
SECONDS = 900


def check(task: dict, source: str) -> str:
    """Why `source` does not solve `task`, or the empty string when it does."""
    statement = task["statement"].rstrip()
    assert statement.endswith("sorry")
    head = statement[: -len("sorry")].rstrip()
    if not source.startswith(head):
        return "the file does not start with the task's statement"
    proof = source[len(head):]
    for word in REFUSED:
        if re.search(rf"(?<![\w.]){re.escape(word)}(?![\w'])", proof):
            return f"the proof contains `{word}`"
    namespace = re.search(r"^namespace (\S+)$", statement, re.M).group(1)
    name = f"{namespace}.solution"
    with tempfile.TemporaryDirectory() as d:
        f = Path(d) / "Candidate.lean"
        f.write_text(f"{source}\n\n#print axioms _root_.{name}\n", encoding="utf-8")
        try:
            run = subprocess.run(["lake", "env", "lean", str(f)], cwd=ROOT, capture_output=True,
                                 text=True, timeout=SECONDS)
        except subprocess.TimeoutExpired:
            return f"not compiled within {SECONDS} s"
    if run.returncode:
        return "Lean reports an error: " + run.stdout[:400]
    # The last report is the one of the line added above.
    reports = re.findall(rf"'{re.escape(name)}' (does not depend on any axioms|"
                         r"depends on axioms: \[([^\]]*)\])", run.stdout)
    if not reports:
        return "no report of the axioms"
    used = {a.strip() for a in reports[-1][1].split(",") if a.strip()}
    if used - AXIOMS:
        return "other axioms: " + ", ".join(sorted(used - AXIOMS))
    return ""


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("directory", type=Path)
    parser.add_argument("-o", "--output", type=Path)
    args = parser.parse_args()
    tasks = [json.loads(line) for line in TASKS.read_text(encoding="utf-8").splitlines()]
    results = []
    for task in tasks:
        f = args.directory / f"{task['id']}.lean"
        why = check(task, f.read_text(encoding="utf-8")) if f.exists() else "no file"
        results.append({"id": task["id"], "pass": not why, "reason": why})
    report = {"passed": sum(r["pass"] for r in results), "tasks": len(results), "results": results}
    text = json.dumps(report, indent=1)
    print(text)
    if args.output:
        args.output.write_text(text + "\n", encoding="utf-8")
    return 0 if all(r["pass"] for r in results) else 1


if __name__ == "__main__":
    sys.exit(main())
