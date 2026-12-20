#!/usr/bin/env python3
"""Does every claim of an assurance case about a tank controller lead down to passing evidence?
The system, its specification and its test are invented.

The argument is written in the Goal Structuring Notation (GSN Community Standard, Version 3): a
top goal, that the controller meets its specification, is argued over each property the
specification lists. Two properties are shown by Englib certificates checked with the case (the
controller's state machine is deterministic and free of deadlock; the integer arithmetic of its
PI loop never overflows), the third by a test report, which Englib lists as evidence still
needed. The checker proves that every link is one GSN permits, that no goal supports itself, and
that every line of the argument ends at evidence that passes.

Four drafts are refused: a goal supported by its context (a link GSN does not permit), a circle
of support, a test still open with a goal left undeveloped, and a solution pointing to a
certificate that fails.

Usage:
    python3 assurance_case_tank.py            # build, check, print a summary
    python3 assurance_case_tank.py --write    # also refresh examples/certificates/

Question: Does every claim of a safety or assurance argument rest on evidence that passes?
Topic: Reliability, risk and quality
"""

from __future__ import annotations

import copy
import json
import shutil
import sys
import tempfile
from pathlib import Path

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, ArgumentError, ArgumentGap, assurance_case_certificate,
                         check)

CERTS = ENGLIB_HOME / "examples" / "certificates"
#: The certificates the solutions point to (they sit next to the case).
EVIDENCE = ["valid_state_machine_tank.json", "valid_integer_ranges_pi.json",
            "invalid_state_machine_tank_overlap.json"]


def cert(ref):
    """Evidence: an Englib certificate file, next to the case."""
    return [{"method": "certificate", "ref": ref}]


CASE = [
    {"id": "G1", "type": "goal", "text": "The tank controller meets its specification TC-1",
     "supportedBy": ["S1"], "inContextOf": ["C1", "A1"]},
    {"id": "C1", "type": "context", "text": "Specification TC-1 of the tank controller"},
    {"id": "A1", "type": "assumption",
     "text": "The level sensor reads the level within one unit"},
    {"id": "S1", "type": "strategy", "text": "Argument over each property TC-1 lists",
     "supportedBy": ["G2", "G3", "G4"], "inContextOf": ["J1"]},
    {"id": "J1", "type": "justification", "text": "TC-1 lists exactly these three properties"},
    {"id": "G2", "type": "goal",
     "text": "The controller never has two enabled actions, nor none",
     "supportedBy": ["Sn1"]},
    {"id": "G3", "type": "goal",
     "text": "The integer arithmetic of the PI loop never overflows", "supportedBy": ["Sn2"]},
    {"id": "G4", "type": "goal", "text": "The pump starts within 2 s of a start command",
     "supportedBy": ["Sn3"]},
    {"id": "Sn1", "type": "solution", "text": "Determinism and deadlock check",
     "evidence": cert("valid_state_machine_tank.json")},
    {"id": "Sn2", "type": "solution", "text": "Integer range check of the PI loop",
     "evidence": cert("valid_integer_ranges_pi.json")},
    {"id": "Sn3", "type": "solution", "text": "Bench test report T-7",
     "evidence": [{"method": "test", "ref": "T-7", "status": "passed"}]},
]


def draft(change):
    """A copy of the case, with `change(elements by id, elements)` applied."""
    c = copy.deepcopy(CASE)
    change({e["id"]: e for e in c}, c)
    return c


def _context_as_support(e, _):
    e["G2"]["supportedBy"] = ["Sn1", "C1"]


def _circle(e, _):
    e["G4"]["supportedBy"] = ["Sn3", "G1"]


def _open(e, elements):
    e["Sn3"]["evidence"][0]["status"] = "open"
    e["S1"]["supportedBy"].append("G5")
    elements.append({"id": "G5", "type": "goal", "text": "The tank never overflows",
                     "undeveloped": True})


def _failing(e, _):
    e["Sn1"]["evidence"] = cert("invalid_state_machine_tank_overlap.json")


GOOD = {"assurance_case_tank": assurance_case_certificate(CASE, name="tank controller")}
BAD = {
    "assurance_case_tank_link": draft(_context_as_support),
    "assurance_case_tank_circle": draft(_circle),
    "assurance_case_tank_open": draft(_open),
    "assurance_case_tank_failing": draft(_failing),
}
BAD = {k: assurance_case_certificate(v, name="tank controller, draft", strict=False)
       for k, v in BAD.items()}


def main() -> int:
    for key in ("assurance_case_tank_link", "assurance_case_tank_circle",
                "assurance_case_tank_open"):
        try:
            assurance_case_certificate(BAD[key]["elements"])
        except (ArgumentError, ArgumentGap) as e:
            print(f"producer: {e}")
    with tempfile.TemporaryDirectory(prefix="englib-case-") as tmp:
        for ref in EVIDENCE:
            shutil.copyfile(CERTS / ref, Path(tmp) / ref)
        paths = []
        for prefix, certs in (("valid", GOOD), ("invalid", BAD)):
            for name, c in certs.items():
                p = Path(tmp) / f"{prefix}_{name}.json"
                p.write_text(json.dumps(c, indent=1, ensure_ascii=False) + "\n")
                paths.append(p)
        results = check(paths)
        names = list(GOOD) + [f"(should fail) {k}" for k in BAD]
        ok_all = True
        print()
        for name, res in zip(names, results):
            print(f"{name:42s} {res.verdict if res.ok else 'REFUSED: ' + str(res.error)}")
            ok_all &= res.ok != name.startswith("(should fail)")
        if "--write" in sys.argv:
            for p in paths:
                shutil.copyfile(p, CERTS / p.name)
            print(f"\nwrote certificates to {CERTS.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
