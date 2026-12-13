#!/usr/bin/env python3
"""Which axial forces and moments does a reinforced concrete column section give at its limits?

A rectangular column section, 300 mm wide and 500 mm deep, with three bars near each face. For
planes of strain at the limits of the materials (the deepest bar stretched to its limit, or the
top shortened to the concrete's limit), the axial force N and the moment M about mid-depth are
computed exactly; the Lean checker proves that they are the integrals of the stresses over the
section. These points draw the section's interaction diagram.

The laws' numbers are invented for the example (a code or tests give the real ones). No code
rule is applied. Units: N, mm, MPa.

Wrong variants are refused: N from the rectangular stress block instead of the parabola, a plane
that shortens the concrete beyond its limit, and a moment taken about the wrong depth.

Usage:
    python3 rc_interaction.py            # build, check, print a summary
    python3 rc_interaction.py --write    # also refresh examples/certificates/

Topic: Beams, columns, frames and trusses
"""

from __future__ import annotations

import json
import sys
from copy import deepcopy
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, ConcreteLaw, SteelLaw, check, rc_interaction_certificate,
                         rc_ultimate_planes)

WIDTH, DEPTH, COVER = 300, 500, 50
BAR_AREA = 3 * 201                 # three bars of 16 mm at each face
LAYERS = [(0, DEPTH, WIDTH)]
BARS = [(COVER, BAR_AREA), (DEPTH - COVER, BAR_AREA)]
CONCRETE = ConcreteLaw(fc=17, strain_peak=F(2, 1000), strain_ultimate=F(35, 10000), exponent=2)
STEEL = SteelLaw(fy=400, modulus=200000, strain_ultimate=F(1, 100))
MID = F(DEPTH, 2)
# The rectangular stress block's numbers for the "wrong" variant (invented).
BLOCK_DEPTH, BLOCK_STRESS = F(8, 10), 17


def column(planes):
    return rc_interaction_certificate(LAYERS, BARS, CONCRETE, STEEL, MID, planes)


def main() -> int:
    planes = rc_ultimate_planes(DEPTH, DEPTH - COVER, CONCRETE, STEEL, count=6)
    good = column(planes)
    # N from a rectangular block over 0.8 x, with x the depth of the neutral axis
    ecu = CONCRETE.strain_ultimate
    x = F(200)
    block = column([(ecu, -ecu / x)])
    p = block["points"][0]
    steel_n = sum(a * max(-400, min(400, 200000 * (ecu - ecu / x * d))) for d, a in BARS)
    n_block = BLOCK_STRESS * WIDTH * BLOCK_DEPTH * x + steel_n
    p["N"] = {"num": n_block.numerator, "den": n_block.denominator}
    too_far = column([(ecu * F(12, 10), -ecu * F(12, 10) / x)])
    wrong_ref = deepcopy(good)
    wrong_ref["reference"] = {"num": 0, "den": 1}
    bad = {"rc_interaction_block": block, "rc_interaction_crushed": too_far,
           "rc_interaction_reference": wrong_ref}
    results = check([good] + list(bad.values()))
    print(f"{'plane (top strain, slope)':34s} {'N (kN)':>10s} {'M (kNm)':>10s}")
    for pt in good["points"]:
        val = lambda r: r["num"] / r["den"]
        print(f"({val(pt['strainTop']):+.5f}, {val(pt['slope']):+.3e})"
              f"{val(pt['N']) / 1e3:20.1f} {val(pt['M']) / 1e6:10.1f}")
    names = ["rc_interaction_column"] + [f"(should fail) {k}" for k in bad]
    ok_all = True
    print()
    for name, res in zip(names, results):
        print(f"{name:36s} {res.verdict if res.ok else 'REFUSED: ' + str(res.error)}")
        ok_all &= res.ok != name.startswith("(should fail)")
    if "--write" in sys.argv:
        out = ENGLIB_HOME / "examples" / "certificates"
        (out / "valid_rc_interaction_column.json").write_text(json.dumps(good, indent=1) + "\n")
        for name, c in bad.items():
            (out / f"invalid_{name}.json").write_text(json.dumps(c, indent=1) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
