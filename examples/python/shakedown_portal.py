#!/usr/bin/env python3
"""A crane frame carries each of its loads once without collapse: does it also survive them coming
back in any order, for years? A portal frame with a sideways force to and fro and a load on its
beam. All data are invented.

The frame has fixed bases, columns of 4 m and a beam of 6 m with a node at mid span. The sideways
force goes from -30 to +30 kN (braking of the crane), the load at mid span from 0 to 100 kN, each on
its own. Members yield in axial force and bending together. The collapse factor for the worst single
load and the shakedown factor for the whole range are both bracketed, and the second is lower.

Usage:
    python3 shakedown_portal.py            # build, check, print a summary
    python3 shakedown_portal.py --write    # also refresh examples/certificates/

Needs NumPy and SciPy (the linear programs).

Topic: Beams, columns, frames and trusses
"""

from __future__ import annotations

import copy
import itertools
import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, PlasticMember, ShakedownCorner, check, frame_collapse,
                         frame_parts, shakedown_certificate, shakedown_factor)

# kN and m. EA and EI of steel sections; strengths in axial force and bending.
COORDS = [(0, 0), (0, 4), (3, 4), (6, 4), (6, 0)]
COLUMN = dict(EA=1_200_000, EI=20_000, axial=1200, bending=100)
BEAM = dict(EA=1_500_000, EI=40_000, axial=1500, bending=150)
MEMBERS = [("left column", 0, 1, COLUMN), ("beam, left half", 1, 2, BEAM),
           ("beam, right half", 2, 3, BEAM), ("right column", 4, 3, COLUMN)]
SUPPORTS = {0: (True, True, True), 4: (True, True, True)}
SIDEWAYS, DOWN = 30, 100


def frame():
    """The parts of the frame and the corners of its range of loads."""
    parts, at = frame_parts(COORDS, [(n, u, v, *m.values()) for n, u, v, m in MEMBERS], SUPPORTS)
    corners = []
    for h, v in itertools.product((-SIDEWAYS, SIDEWAYS), (0, DOWN)):
        load = [0] * len(at)
        load[at[1, 0]], load[at[2, 1]] = h, -v
        corners.append(ShakedownCorner(f"{h} kN sideways, {v} kN down", load))
    return parts, corners


def main() -> int:
    parts, corners = frame()
    good, bad = (shakedown_certificate(parts, corners, required=g) for g in (F(5, 4), F(7, 5)))
    broken = copy.deepcopy(good)
    broken["mechanism"]["multipliers"][0][0][0] = 1         # the cycle no longer closes
    GOOD = {"shakedown_portal": good, "shakedown_portal_never_settles": bad}
    BAD = {"shakedown_portal_mechanism": broken}
    results = check(list(GOOD.values()) + list(BAD.values()))
    names = list(GOOD) + [f"(should fail) {k}" for k in BAD]
    ok_all = [r.verdict for r in results[:2]] == ["shakes-down", "no-shakedown"]
    for name, res in zip(names, results):
        print(f"{name:44s} {res.verdict if res.ok else 'REFUSED: ' + str(res.error)}")
        ok_all &= res.ok != name.startswith("(should fail)")
    low, high = shakedown_factor(parts, corners)
    members = [PlasticMember(u, v, axial=F(m["axial"]), shear=F(10**6), bending=F(m["bending"]))
               for _, u, v, m in MEMBERS]
    once = frame_collapse(COORDS, members, {1: (SIDEWAYS, 0, 0), 2: (0, -DOWN, 0)}, SUPPORTS)[0]
    print(f"\ncollapse of the frame under one load, both at their largest: {float(once):.3f}")
    print(f"shakedown for the whole range, in any order: {float(low):.3f}")
    ok_all &= high is not None and low <= high and low < once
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
