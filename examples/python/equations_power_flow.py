#!/usr/bin/env python3
"""Power flow: a load fed by one line from a strong grid. What are the voltage and its angle at
the load, for every load in its range? The equations have two solutions (normal voltage and a
very low one, where the grid would collapse); the check proves that the box around the normal
one holds exactly one. Per-unit values, all invented.

Usage:
    python3 equations_power_flow.py            # build, check, print a summary
    python3 equations_power_flow.py --write    # also refresh examples/certificates/

Topic: Electrical power and wiring
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, cos, equations_certificate, inp, sin

# Unknowns: voltage at the load (per unit) and its angle (radians). Parameters: load power P
# and reactive power Q (per unit).
V, ANGLE, P, Q = inp(0), inp(1), inp(2), inp(3)
SOURCE = 1          # voltage of the grid, per unit, angle 0
X = F(1, 10)        # reactance of the line, per unit (no resistance)
EQUATIONS = [
    SOURCE * V * sin(ANGLE) / X + P,                  # power sent into the load bus = -P
    (V * V - SOURCE * V * cos(ANGLE)) / X + Q,        # reactive power into the load bus = -Q
]
UNKNOWNS = [("voltage pu", F(95, 100)), ("angle rad", F(-1, 10))]
PARAMETERS = [("load P pu", F(8, 10), 1), ("load Q pu", F(3, 10), F(4, 10))]

GOOD = {"equations_power_flow": equations_certificate(
    equations=EQUATIONS, unknowns=UNKNOWNS, parameters=PARAMETERS)}
# The same boxes, but the load may now reach 1.6 per unit: the voltage drops out of the boxes.
bad = json.loads(json.dumps(GOOD["equations_power_flow"]))
bad["parameters"][0]["hi"] = {"num": 16, "den": 10}
BAD = {"equations_power_flow_heavy_load": bad}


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
