#!/usr/bin/env python3
"""Bound a classifier's error rate and calibrate its prediction sets. All data are invented.

Usage:
    python3 conformal_coverage.py            # build, check, print a summary
    python3 conformal_coverage.py --write    # also refresh examples/certificates/

Question: What does a test set prove about a classifier's error rate and prediction sets?
Topic: How wrong can a computer model be?

A classifier with three classes gives each class a probability. Its score for a class is one
minus that probability (small when the class fits). The error rate on a test set gets an upper
confidence bound (exact binomial tail); the scores of the true classes on a calibration set
give the threshold of split conformal prediction (arXiv:2107.07511), and the prediction set of
a new item is every class whose score is at most the threshold.
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check
from englib_cert.conformal import (conformal_coverage_certificate, conformal_rank,
                                   conformal_threshold, error_rate_bound_certificate)

# --- error rate: 400 test items, 9 misclassified (their positions are invented) ---
WRONG = {17, 58, 96, 131, 177, 204, 263, 318, 377}
OUTCOMES = [1 if i in WRONG else 0 for i in range(400)]
ERROR_RATE = error_rate_bound_certificate(outcomes=OUTCOMES, risk=F(1, 20))
# counts only: 1000 items without an error show 0.3% at 95%, since 0.997^1000 < 0.05
NO_ERROR = error_rate_bound_certificate(items=1000, errors=0, risk=F(1, 20), bound=F(3, 1000))

# --- conformal prediction: 39 calibration items, coverage 90% ---
# Scores of the true class, 1 - probability, in thousandths (invented, with ties).
CALIBRATION = [F(s, 1000) for s in (
    12, 48, 305, 77, 150, 9, 233, 61, 690, 95, 27, 188, 840, 33, 120, 71, 266, 18, 350, 104,
    44, 910, 83, 199, 15, 140, 780, 56, 222, 38, 171, 960, 66, 290, 21, 112, 380, 48, 249)]
RISK = F(1, 10)
# Test items: the score of each of the three classes, and the true class.
TESTS = [
    ([F(40, 1000), F(985, 1000), F(975, 1000)], 0),   # confident and right: one class
    ([F(550, 1000), F(600, 1000), F(850, 1000)], 1),  # unsure between two classes: both kept
    ([F(900, 1000), F(250, 1000), F(850, 1000)], 0),  # wrong: the true class is left out
    ([F(660, 1000), F(670, 1000), F(670, 1000)], 2),  # no idea: every class kept
    ([F(90, 1000), F(930, 1000), F(980, 1000)], None),  # label unknown
]
COVERAGE = conformal_coverage_certificate(scores=CALIBRATION, risk=RISK, tests=TESTS)
# A rounded-up threshold is also valid (more cautious).
ROUNDED = conformal_coverage_certificate(scores=CALIBRATION, risk=RISK, threshold=F(4, 5))

GOOD = {"error_rate_bound": ERROR_RATE, "error_rate_bound_no_error": NO_ERROR,
        "conformal_coverage": COVERAGE, "conformal_coverage_rounded": ROUNDED}

_RANK = conformal_rank(len(CALIBRATION), RISK)
_WRONG_SET = json.loads(json.dumps(COVERAGE))
_WRONG_SET["tests"][1]["set"] = [1]
BAD = {
    # one step of the grid below the least bound
    "error_rate_bound_below": {**ERROR_RATE,
                               "bound": float(F(str(ERROR_RATE["bound"])) - F(1, 10000))},
    # one error not counted
    "error_rate_bound_miscount": {**ERROR_RATE, "errors": 8},
    # the score one rank below the threshold's: 35 of 40 positions, less than 90%
    "conformal_coverage_low": conformal_coverage_certificate(
        scores=CALIBRATION, risk=RISK, threshold=sorted(CALIBRATION)[_RANK - 2]),
    # 8 calibration items cannot give 90%: the rank would be 9
    "conformal_coverage_few": {**ROUNDED, "scores": ROUNDED["scores"][:8]},
    # a prediction set that leaves out a class below the threshold
    "conformal_coverage_wrong_set": _WRONG_SET,
}


def main() -> int:
    print(f"error rate: {sum(OUTCOMES)} errors in {len(OUTCOMES)} items, at most "
          f"{ERROR_RATE['bound']} at 95% confidence")
    print(f"conformal threshold: rank {_RANK} of {len(CALIBRATION)}, "
          f"{conformal_threshold(CALIBRATION, RISK)}; sets "
          f"{[t['set'] for t in COVERAGE['tests']]}")
    results = check(list(GOOD.values()) + list(BAD.values()))
    names = list(GOOD) + [f"(should fail) {k}" for k in BAD]
    ok_all = True
    for name, res in zip(names, results):
        print(f"{name:52s} {res.verdict if res.ok else 'REFUSED: ' + str(res.error)}")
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
