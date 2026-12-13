#!/usr/bin/env python3
"""Three reservoirs joined at one junction: what is the head at the junction, and the flow in
each pipe? Four equations solved together, for every level of the top reservoir and every pipe
roughness in their ranges. All data are invented.

Usage:
    python3 equations_reservoirs.py            # build, check, print a summary
    python3 equations_reservoirs.py --write    # also refresh examples/certificates/

Topic: Pipes, pumps, tanks and water
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, equations_certificate, inp

# Unknowns: head at the junction (m), flows from reservoirs 1 and 2 and to reservoir 3 (m³/s).
H, Q1, Q2, Q3 = inp(0), inp(1), inp(2), inp(3)
# Parameters: level of reservoir 1 (m), and a roughness factor on all pipes (1 = as new).
Z1, ROUGH = inp(4), inp(5)
Z2, Z3 = 80, 20  # levels of reservoirs 2 and 3, m
# Head loss in each pipe: r Q² (m, Q in m³/s), r from length, diameter and friction (invented).
R1, R2, R3 = 2000, 3000, 1500
EQUATIONS = [
    Z1 - H - ROUGH * R1 * Q1 * Q1,   # pipe 1: from reservoir 1 to the junction
    Z2 - H - ROUGH * R2 * Q2 * Q2,   # pipe 2: from reservoir 2 to the junction
    H - Z3 - ROUGH * R3 * Q3 * Q3,   # pipe 3: from the junction to reservoir 3
    Q1 + Q2 - Q3,                    # what flows in flows out
]
UNKNOWNS = [("junction head m", 60), ("Q1 m3/s", F(1, 10)), ("Q2 m3/s", F(1, 20)),
            ("Q3 m3/s", F(15, 100))]
PARAMETERS = [("level of reservoir 1 m", 99, 101), ("roughness factor", F(95, 100), F(105, 100))]

GOOD = {"equations_reservoirs": equations_certificate(
    equations=EQUATIONS, unknowns=UNKNOWNS, parameters=PARAMETERS)}
# The same box, but the level of reservoir 1 may now drop to 90 m: the solution can leave the
# box, so the check is refused.
bad = json.loads(json.dumps(GOOD["equations_reservoirs"]))
bad["parameters"][0]["lo"] = {"num": 90, "den": 1}
BAD = {"equations_reservoirs_low_level": bad}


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
