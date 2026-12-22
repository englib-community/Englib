#!/usr/bin/env python3
"""Bound the failure rate of pumps from their operating hours. All data are invented.

Usage:
    python3 failure_rate_bound.py            # build, check, print a summary
    python3 failure_rate_bound.py --write    # also refresh examples/certificates/

Question: What failure rate (or MTBF) do operating hours with few or no failures demonstrate?
Topic: Reliability, risk and quality
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, check, failure_rate_bound, failure_rate_bound_certificate,
                         fraction_text, read_fraction)

# 50 000 pump hours without failure, 90% confidence: the least rate on the grid (about ln 10 / T).
ZERO = failure_rate_bound_certificate(exposure=50000, failures=0, risk=F(1, 10))
# 120 000 hours, 3 failures, 80% confidence.
THREE = failure_rate_bound_certificate(exposure=120000, failures=3, risk=F(1, 5))

GOOD = {"failure_rate_bound": ZERO, "failure_rate_bound_three": THREE}
BAD = {
    # half the least bound: 50 000 hours cannot show it
    "failure_rate_bound_tight": {**ZERO, "bound": fraction_text(read_fraction(ZERO["bound"]) / 2)},
    # one grid step below the least mean
    "failure_rate_bound_below": failure_rate_bound_certificate(
        exposure=120000, failures=3, risk=F(1, 5),
        bound=failure_rate_bound(120000, 3, F(1, 5)) - F(1, 10000) / 120000),
    "failure_rate_bound_exposure": {**ZERO, "exposure": 0},
    "failure_rate_bound_risk": {**ZERO, "risk": 0},
}


def main() -> int:
    for name, c in GOOD.items():
        print(f"{name}: rate at most {c['bound']} per hour, MTBF at least "
              f"{1 / float(read_fraction(c['bound'])):.0f} h at confidence "
              f"{1 - float(read_fraction(c['risk']))}")
    results = check(list(GOOD.values()) + list(BAD.values()))
    names = list(GOOD) + [f"(should fail) {k}" for k in BAD]
    ok_all = True
    for name, res in zip(names, results):
        print(f"{name:44s} {res.verdict if res.ok else 'REFUSED: ' + str(res.error)}")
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
