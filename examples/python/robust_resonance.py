#!/usr/bin/env python3
"""Does a machine stay within its vibration limit near resonance, for every speed, stiffness,
mass, damping and unbalance in their ranges? All data are invented.

Usage:
    python3 robust_resonance.py            # build, check, print a summary
    python3 robust_resonance.py --write    # also refresh examples/certificates/

Topic: Vibration
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, inp, robust_certificate, sqrt

U, K, M, C, W = inp(0), inp(1), inp(2), inp(3), inp(4)
# Steady vibration of a machine on a spring and damper, shaken by an unbalance `u` (kg m) at
# speed `w` (rad/s): amplitude u w² / √((k − m w²)² + (c w)²), in m. It is highest near
# resonance, where k = m w², inside the speed range.
AMPLITUDE = U * W ** 2 / sqrt((K - M * W ** 2) ** 2 + (C * W) ** 2)
INPUTS = [("unbalance kg m", F(9, 1000), F(11, 1000)),
          ("stiffness N/m", 950_000, 1_050_000),
          ("mass kg", 95, 105),
          ("damping N s/m", 1800, 2200),
          ("speed rad/s", 80, 120)]

# The highest amplitude is about 0.645 mm: a limit of 0.65 mm holds, 0.64 mm does not.
GOOD = {"robust_resonance": robust_certificate(formula=AMPLITUDE, inputs=INPUTS,
                                               high=F(65, 100000))}
BAD = {"robust_resonance_tight": robust_certificate(formula=AMPLITUDE, inputs=INPUTS,
                                                    high=F(64, 100000))}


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
