#!/usr/bin/env python3
"""Does a pump give enough head over its whole duty range, read on the maker's smooth curve? The
pump runs at a speed that varies, so its curve is scaled by the affinity laws: at speed n, flow Q
gives the head of flow Q n0/n on the curve, times (n/n0)². All data are invented.

Usage:
    python3 robust_pump_curve.py            # build, check, print a summary
    python3 robust_pump_curve.py --write    # also refresh examples/certificates/

Topic: Pipes, pumps, tanks and water
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, curve, inp, robust_certificate

Q, N = inp(0), inp(1)
N0 = 1450  # speed of the maker's curve, rpm
# Maker's curve at N0 (invented): flow m³/h, head m. Read on a smooth curve through the points,
# with slopes chosen so that it does not overshoot between them.
PUMP = [(0, 32), (20, 31.5), (40, 30), (60, 27), (80, 22.5), (100, 16)]
HEAD = (N / N0) ** 2 * curve(Q * N0 / N, PUMP)
INPUTS = [("flow m3/h", 30, 60), ("speed rpm", 1400, 1500)]

# The system needs at least 24 m at every flow from 30 to 60 m³/h, at every speed from 1400 to
# 1500 rpm.
GOOD = {"robust_pump_curve": robust_certificate(formula=HEAD, inputs=INPUTS, low=24)}
# At least 26 m: no, at 60 m³/h and 1400 rpm the head is about 25 m.
BAD = {"robust_pump_curve_high": robust_certificate(formula=HEAD, inputs=INPUTS, low=26)}


def main() -> int:
    results = check(list(GOOD.values()) + list(BAD.values()))
    names = list(GOOD) + [f"(should fail) {k}" for k in BAD]
    ok_all = True
    for name, res in zip(names, results):
        print(f"{name:34s} {res.verdict if res.ok else 'REFUSED: ' + str(res.error)}")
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
