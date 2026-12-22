#!/usr/bin/env python3
"""Bound the failure probability of a valve from its acceptance tests. All data are invented.

Usage:
    python3 failure_probability_bound.py            # build, check, print a summary
    python3 failure_probability_bound.py --write    # also refresh examples/certificates/

Question: What failure probability do tests with few or no failures demonstrate?
Topic: Reliability, risk and quality
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, check, failure_probability_bound,
                         failure_probability_bound_certificate)

# 59 demands with no failure: the classic zero-failure test, (1 - 0.05)^59 < 0.05.
ZERO = failure_probability_bound_certificate(trials=59, failures=0, risk=F(1, 20), bound=F(1, 20))
# 200 demands, 2 failures: the least bound at 90% confidence, on a grid of 1/10000.
TWO = failure_probability_bound_certificate(trials=200, failures=2, risk=F(1, 10))

GOOD = {"failure_probability_bound": ZERO, "failure_probability_bound_two": TWO}
BAD = {
    # 59 demands cannot show 4%: (0.96)^59 = 0.09 > 0.05
    "failure_probability_bound_tight": failure_probability_bound_certificate(
        trials=59, failures=0, risk=F(1, 20), bound=F(1, 25)),
    # one step below the least bound on the grid
    "failure_probability_bound_below": failure_probability_bound_certificate(
        trials=200, failures=2, risk=F(1, 10),
        bound=failure_probability_bound(200, 2, F(1, 10)) - F(1, 10000)),
    "failure_probability_bound_count": {**ZERO, "failures": 60},
    "failure_probability_bound_risk": {**ZERO, "risk": 1},
}


def main() -> int:
    print(f"least bound, 2 failures in 200 trials, 90% confidence: {TWO['bound']}")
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
