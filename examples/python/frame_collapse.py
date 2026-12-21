#!/usr/bin/env python3
"""Does a portal frame carry 1.5 times its wind and floor loads, as a ductile frame? The
collapse factor is bracketed by a static state and a mechanism. All data are invented.

Usage:
    python3 frame_collapse.py            # build, check, print a summary
    python3 frame_collapse.py --write    # also refresh examples/certificates/

Needs NumPy and SciPy (the linear program).

Topic: Beams, columns, frames and trusses
"""

from __future__ import annotations

import copy
import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, PlasticMember, check, frame_collapse,
                         frame_collapse_certificate)

# kN and m. Columns 4 m high with fixed bases, a 6 m beam with a node at mid span.
COORDS = [(0, 0), (0, 4), (3, 4), (6, 4), (6, 0)]
COLUMN = dict(axial=F(1200), shear=F(400), bending=F(100))
BEAM = dict(axial=F(1500), shear=F(500), bending=F(150))
MEMBERS = [PlasticMember(0, 1, **COLUMN), PlasticMember(1, 2, **BEAM),
           PlasticMember(2, 3, **BEAM), PlasticMember(4, 3, **COLUMN)]
LOADS = {1: (20, 0, 0), 2: (0, -80, 0)}  # wind at the top of the left column, floor load
SUPPORTS = {0: (True, True, True), 4: (True, True, True)}


def main() -> int:
    sol = frame_collapse(COORDS, MEMBERS, LOADS, SUPPORTS)
    good = frame_collapse_certificate(COORDS, MEMBERS, LOADS, SUPPORTS, 1.5, solution=sol)
    high = frame_collapse_certificate(COORDS, MEMBERS, LOADS, SUPPORTS, 3, solution=sol)
    moved = copy.deepcopy(good)
    moved["motion"][0][0] = {"num": 1, "den": 100}  # the base slides
    GOOD = {"frame_collapse_portal": good}
    BAD = {"frame_collapse_required": high, "frame_collapse_support": moved}
    results = check(list(GOOD.values()) + list(BAD.values()))
    names = list(GOOD) + [f"(should fail) {k}" for k in BAD]
    ok_all = True
    for name, res in zip(names, results):
        print(f"{name:40s} {res.verdict if res.ok else 'REFUSED: ' + str(res.error)}")
        ok_all &= res.ok != name.startswith("(should fail)")
    print(f"\nstatic factor {float(sol[0]):.4f}")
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
