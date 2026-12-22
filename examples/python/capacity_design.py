#!/usr/bin/env python3
"""Do the beams and braces of a small steel frame give way before anything brittle?

An invented frame (all data invented, not from any code; kN and m): a beam of 6 m between two
columns, and a diagonal brace in the next bay. The chosen fuses are the plastic hinges at the
two beam ends (bending strength 300 kNm) and the brace (800 kN in tension, 450 kN in
compression, where it buckles). The overstrength factor, 1.25 here, is a project choice; a real
check takes it from the code that applies, cited by issuer, edition and clause.

The protected parts and their demands, from the equilibrium of free bodies:

* the beam's shear: `(M_left + M_right) / 6` plus 90 kN from gravity; shear strength 230 kN;
* the column at the left joint: the moment of the left hinge; strength 420 kNm;
* the brace's end connection: the brace force; strength 1050 kN in tension, 600 kN in
  compression;
* the foundation under the brace: its vertical share, 3/5 of the brace force, plus 150 kN of
  gravity; strength 800 kN up and 500 kN down (as magnitudes);
* the left column under axial force and bending together: its axial force `N` (compression
  positive) is 3/5 of the brace force plus 400 kN of gravity, its moment `M` that of the left
  hinge; `(N, M)` must stay in an invented polygon, `N + 4 |M| <= 3000` and `N >= -800` (a real
  one comes from the column's interaction domain, as given by a code or by `rc-interaction`).

The certificate claims that each part holds whatever the fuses carry up to their overstrength.

Usage:
    python3 capacity_design.py            # build, check, print a summary
    python3 capacity_design.py --write    # also refresh examples/certificates/

Topic: Beams, columns, frames and trusses
"""

from __future__ import annotations

import copy
import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, capacity_design, capacity_design_certificate, check,
                         interaction_parts)

FUSES = [
    {"name": "beam left hinge", "strength": 300},
    {"name": "beam right hinge", "strength": 300},
    {"name": "brace", "strength": 800, "reverse": 450},
]
PARTS = [
    {"name": "beam shear", "demand": [("beam left hinge", F(1, 6)), ("beam right hinge", F(1, 6))],
     "other": 90, "strength": 230},
    {"name": "left column", "demand": [("beam left hinge", 1)], "strength": 420},
    {"name": "brace connection", "demand": [("brace", 1)], "strength": 1050, "reverse": 600},
    {"name": "brace foundation", "demand": [("brace", F(3, 5))], "other": 150,
     "strength": 800, "reverse": 500},
] + interaction_parts("left column N-M", [("brace", F(3, 5))], [("beam left hinge", 1)],
                      [(1, 4, 3000), (1, -4, 3000), (-1, 0, 800)], axial_other=400)
OVERSTRENGTH = F(5, 4)


def main() -> int:
    for r in capacity_design(FUSES, PARTS, OVERSTRENGTH):
        print(f"{r['name']:18s} demand {float(r['lower']):8.1f} to {float(r['upper']):8.1f}"
              f"  {'holds' if r['holds'] else 'FAILS FIRST'}")
    good = capacity_design_certificate(FUSES, PARTS, OVERSTRENGTH)
    weak = copy.deepcopy(good)  # a beam weaker in shear: it fails before the hinges form
    weak["parts"][0]["strength"] = {"num": 200, "den": 1}
    nominal = copy.deepcopy(good)  # the connection sized for the nominal brace strength only
    nominal["parts"][2]["strength"] = {"num": 900, "den": 1}
    small = copy.deepcopy(good)  # a column domain too small for the hinge and the brace
    small["parts"][4]["strength"] = {"num": 2400, "den": 1}
    GOOD = {"capacity_design_frame": good}
    BAD = {"capacity_design_beam_shear": weak, "capacity_design_connection": nominal,
           "capacity_design_column_domain": small}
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
