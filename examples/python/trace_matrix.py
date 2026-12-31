#!/usr/bin/env python3
"""Is every requirement traced down to a passing test, and every test up to a requirement?

A small life cycle for a braking function: system requirements, high-level requirements,
low-level requirements and tests. All data are invented.

Usage:
    python3 trace_matrix.py            # build, check, print a summary
    python3 trace_matrix.py --write    # also refresh examples/certificates/

Question: Are the requirements, design items and tests of a life cycle traced in both
    directions, with nothing untraced but what is declared?
Topic: Reliability, risk and quality
"""

from __future__ import annotations

import copy
import json
import sys

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, trace_matrix_certificate

LEVELS = ["system requirement", "high-level requirement", "low-level requirement", "test"]
ITEMS = [
    {"id": "SR1", "level": LEVELS[0], "text": "The car stops within 45 m from 50 km/h."},
    {"id": "HR1", "level": LEVELS[1], "text": "Braking starts within 1.5 s of the pedal."},
    {"id": "HR2", "level": LEVELS[1], "text": "The brake force is at least 5 m/s2."},
    {"id": "LR1", "level": LEVELS[2], "text": "The pedal signal is read every 10 ms."},
    {"id": "LR2", "level": LEVELS[2], "text": "The force command is limited to 8 m/s2."},
    {"id": "LR3", "level": LEVELS[2], "text": "The pedal sensor is tested every second.",
     "derived": True},
    {"id": "T1", "level": LEVELS[3], "status": "passed"},
    {"id": "T2", "level": LEVELS[3], "status": "passed"},
    {"id": "T3", "level": LEVELS[3], "status": "passed"},
]
LINKS = [("SR1", "HR1"), ("SR1", "HR2"), ("HR1", "LR1"), ("HR2", "LR2"), ("LR1", "T1"),
         ("LR2", "T2"), ("LR3", "T3")]
# LR3 is derived: the design asks for it and no requirement above does. It is allowed to have no
# parent, and the report counts it so that the safety assessment sees it.

GOOD = {"trace_matrix": trace_matrix_certificate(LEVELS, ITEMS, LINKS)}


def changed(items=None, links=None, levels=None) -> dict:
    """A copy of the matrix with something changed."""
    return trace_matrix_certificate(levels or LEVELS, copy.deepcopy(items or ITEMS),
                                    links if links is not None else LINKS)


def without(ident) -> list:
    return [x for x in ITEMS if x["id"] != ident]


BAD = {
    # HR2 is traced to nothing below it
    "trace_matrix_untraced_down": changed(links=[l for l in LINKS if l[0] != "HR2"]),
    # a test with no requirement above it
    "trace_matrix_orphan_test": changed(links=[l for l in LINKS if l[1] != "T2"]),
    # a link that skips a level
    "trace_matrix_skips_level": changed(links=LINKS + [("SR1", "LR1")]),
    # a requirement that nothing above asks for, and not declared derived
    "trace_matrix_undeclared_derived": changed(items=[
        {k: v for k, v in x.items() if k != "derived"} for x in ITEMS]),
    # a test that failed
    "trace_matrix_failed_test": changed(items=[
        dict(x, status="failed") if x["id"] == "T2" else x for x in ITEMS]),
    # a link to an item that does not exist
    "trace_matrix_missing_item": changed(items=without("T1")),
}


def main() -> int:
    results = check(list(GOOD.values()) + list(BAD.values()))
    names = list(GOOD) + [f"(should fail) {k}" for k in BAD]
    ok_all = True
    for name, res in zip(names, results):
        print(f"{name:42s} {res.verdict if res.ok else 'REFUSED: ' + str(res.error)[:100]}")
        ok_all &= res.ok != name.startswith("(should fail)")
    if "--write" in sys.argv:
        out = ENGLIB_HOME / "examples" / "certificates"
        for prefix, certs in (("valid", GOOD), ("invalid", BAD)):
            for name, c in certs.items():
                (out / f"{prefix}_{name}.json").write_text(json.dumps(c, indent=1) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
