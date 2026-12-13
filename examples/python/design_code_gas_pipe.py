#!/usr/bin/env python3
"""A steel gas pipeline in the United States: is its pressure within the design pressure of
49 CFR 192.105, for every gas temperature in its range? The checker proves the rule as copied
here. All pipe data are invented.

NEEDS REVIEW. The formula and factors below were copied from the text of 49 CFR Part 192 as
reproduced by Cornell LII (https://www.law.cornell.edu/cfr/text/49/192.105, .111, .113, .115),
read on 6 December 2026. The official eCFR could not be read that day. A qualified person must
check them against the official eCFR text in force before anyone relies on this example.

    P = (2 S t / D) x F x E x T                                         (49 CFR 192.105(a))
    F = 0.60 for a Class 2 location                                     (49 CFR 192.111(a))
    E = 1.00 for API Spec 5L seamless pipe                              (49 CFR 192.113, Table 1)
    T = 1.000 at 250 F or less, 0.967 at 300 F, 0.933 at 350 F,        (49 CFR 192.115)
        interpolated between

Paragraph 192.105(b) (cold-expanded pipe later heated) and the lower factors of 192.111(b)-(d)
(road and railway crossings, stations, platforms) do not apply to this invented case. Checking
that they do not is part of the review.

Usage:
    python3 design_code_gas_pipe.py            # build, check, print a summary
    python3 design_code_gas_pipe.py --write    # also refresh examples/certificates/

Topic: Pipes, pumps, tanks and water
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, design_code_certificate, inp, table

RULE = {"issuer": "United States, Pipeline and Hazardous Materials Safety Administration",
        "identifier": "49 CFR Part 192",
        "edition": "text read on 2026-12-06 (Cornell LII copy); 192.113 as amended by "
                   "Amdt. 192-156, 90 FR 40763, Aug. 21, 2025",
        "jurisdiction": "US", "force": "binding"}

PRESSURE, S, T_WALL, D, TEMP = (inp(i) for i in range(5))
# 49 CFR 192.115: temperature derating factor, gas temperature in degrees F.
DERATING = [(-100, 1), (250, 1), (300, F(967, 1000)), (350, F(933, 1000))]
E = 1               # 49 CFR 192.113, Table 1: API Spec 5L, seamless


def cert(location_factor, pressure_hi):
    design = 2 * S * T_WALL / D * location_factor * E * table(TEMP, DERATING)
    return design_code_certificate(
        rule=RULE,
        inputs=[("operating pressure psig", 900, pressure_hi),
                ("specified minimum yield strength psi", 52000, 52000),
                ("nominal wall thickness in", F(250, 1000), F(250, 1000)),
                ("nominal outside diameter in", F(1275, 100), F(1275, 100)),
                ("gas temperature F", 40, 300)],
        checks=[("pressure within the design pressure", "192.105(a), 192.111(a), 192.113, 192.115",
                 PRESSURE, design)])


# Class 2 (F = 0.60): design pressure about 1183 psig at 300 F, so 1150 psig passes.
GOOD = {"design_code_gas_pipe": cert(F(60, 100), 1150)}
# Class 3 (F = 0.50): design pressure about 986 psig at 300 F, below 1150 psig.
BAD = {"design_code_gas_pipe_class3": cert(F(50, 100), 1150)}


def main() -> int:
    results = check(list(GOOD.values()) + list(BAD.values()))
    names = list(GOOD) + [f"(should fail) {k}" for k in BAD]
    ok_all = True
    for name, res in zip(names, results):
        print(f"{name:40s} {res.verdict if res.ok else 'REFUSED: ' + str(res.error)}")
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
