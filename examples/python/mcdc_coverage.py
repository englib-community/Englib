#!/usr/bin/env python3
"""Do these tests reach MC/DC of the decision "A and (B or C)"?

The decision of a brake-release check: the door is closed (A) and either the key is in (B) or the
remote is present (C). Four tests are enough for three conditions (n + 1). All data are invented.

Usage:
    python3 mcdc_coverage.py            # build, check, print a summary
    python3 mcdc_coverage.py --write    # also refresh examples/certificates/

Question: Does a set of tests show that each condition of a decision independently changes its
    outcome (modified condition/decision coverage)?
Topic: Reliability, risk and quality
"""

from __future__ import annotations

import json
import sys

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, mcdc_coverage_certificate

CONDITIONS = ["A", "B", "C"]
DECISION = {"and": ["A", {"or": ["B", "C"]}]}
TESTS = [
    {"A": True, "B": True, "C": False},    # 0: true
    {"A": False, "B": True, "C": False},   # 1: A changed: false
    {"A": True, "B": False, "C": False},   # 2: B changed: false
    {"A": True, "B": False, "C": True},    # 3: C changed from test 2: true
]
PAIRS = {"A": (0, 1), "B": (0, 2), "C": (2, 3)}

GOOD = {"mcdc_coverage": mcdc_coverage_certificate(CONDITIONS, DECISION, TESTS, PAIRS)}


def with_pairs(**changes) -> dict:
    """The certificate with some pairs replaced."""
    return mcdc_coverage_certificate(CONDITIONS, DECISION, TESTS, {**PAIRS, **changes})


BAD = {
    # tests 0 and 3 differ in B and C: not a pair for C
    "mcdc_coverage_two_differ": with_pairs(C=(0, 3)),
    # tests 0 and 1 are the pair of A; B cannot use them (they differ in A)
    "mcdc_coverage_wrong_condition": with_pairs(B=(0, 1)),
    # tests 2 and 4 differ in A alone, but both give false: A did not change the outcome
    "mcdc_coverage_same_outcome": mcdc_coverage_certificate(
        CONDITIONS, DECISION, TESTS + [{"A": False, "B": False, "C": False}],
        {**PAIRS, "A": (2, 4)}),
    # a "pair" of the same test shows nothing
    "mcdc_coverage_no_difference": with_pairs(C=(2, 2)),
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
