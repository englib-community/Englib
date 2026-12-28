#!/usr/bin/env python3
"""Prove that a mechanism draws the path that it was designed for, and where its stroke ends.

**A straight line from a four-bar linkage, by hand.** The fixed pivots A = (0, 0) and D = (2, 0) are
2 apart, the crank AB has length 1, the coupler BC and the rocker CD have length 2.5. The point P
lies on the coupler as far beyond C as B is before it: P = 2 C − B. At 180°, B = (−1, 0) and
C = (0.5, 2), because half of BD is 1.5 and 1.5-2-2.5 is a right triangle: P = (2, 4). At 90°
and 270° the same calculation gives P = (4, 4) and P = (0, 4). So a check at these three angles
finds a perfect line y = 4. Between them P is up to 0.0098 above it. The checker proves 0.01 for
every angle from 90° to 270°, and refuses 0.009. It also proves that P goes along the line almost
evenly: it is never more than 0.06 away from the place that belongs to the angle.

**Where the stroke of a piston ends, by hand.** A crank of 50 mm and a rod of 160 mm move a piston
on a line 15 mm beside the centre. The piston is farthest where crank and rod lie on one line:

    x = √(210² − 15²) = 209.46 mm at arcsin (15/210) = 4.10°,
    x = √(110² − 15²) = 108.97 mm at 180° + arcsin (15/110) = 187.84°.

So the way back takes 183.74° of the turn and the way out 176.26°. The checker proves both ends of
the stroke: the value, and the angles between which it is reached.

Usage:
    python3 coupler_curve.py            # build, check, print a summary
    python3 coupler_curve.py --write    # also refresh examples/certificates/

Question: Does a point of a linkage follow the wanted line, and where does a stroke end?
Topic: Machines and mechanical parts
"""

from __future__ import annotations

import json
import sys

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, linkage_certificate, linkage_positions


def straight_line(within, evenly=0.06) -> dict:
    """The linkage that draws a nearly straight line."""
    return linkage_certificate(
        points=[{"name": "A", "fixed": [0, 0]}, {"name": "D", "fixed": [2, 0]},
                {"name": "B", "around": "A", "at": [1, 0]}, {"name": "C", "start": [1.5, 2.449]},
                {"name": "P", "on": ["B", "C"], "at": [2, 0]}],
        links=[("B", "C", 2.5), ("C", "D", 2.5)], start_within=0.01, steps=0,
        paths=[{"name": "line", "point": "P", "within": within, "corners": [[4, 4], [0, 4]],
                "between": [90, 270]},
               {"name": "evenly", "point": "P", "within": evenly,
                "corners": [[90, 4, 4], [270, 0, 4]]}])


def stroke(last_angle=6) -> dict:
    """A piston beside the centre of its crank (mm), with both ends of its stroke."""
    piston = {"type": "position", "points": ["piston"], "direction": [1, 0]}
    return linkage_certificate(
        points=[{"name": "centre", "fixed": [0, 0]},
                {"name": "pin", "around": "centre", "at": [50, 0]},
                {"name": "piston", "start": [209, 15]}],
        links=[("pin", "piston", 160)], start_within=1, steps=0,
        guides=[{"point": "piston", "through": [0, 15], "direction": [1, 0]}],
        limits=[{"name": "far end", **piston, "max": 209.47, "reaches": 209.46,
                 "between": [2, last_angle]},
                {"name": "near end", **piston, "min": 108.97, "reaches": 108.98,
                 "between": [186, 190]}])


def main() -> int:
    good = {"straight_line": straight_line(0.01), "stroke": stroke()}
    bad = {"straight_line_narrow": straight_line(0.009), "stroke_angle": stroke(last_angle=3)}
    print("straight line: crank angle, place of P")
    for angle, p in linkage_positions(good["straight_line"], 24):
        print(f"  {angle:5.0f}°  ({p['P'][0]:7.4f}, {p['P'][1]:7.4f})")
    results = check(list(good.values()) + list(bad.values()))
    ok_all = True
    print()
    for name, res in zip(list(good) + list(bad), results):
        print(f"{name:20s} {res.verdict if res.ok else 'REJECTED: ' + str(res.error)}")
        ok_all &= res.ok == (name in good)
    if "--write" in sys.argv:
        out = ENGLIB_HOME / "examples" / "certificates"
        for prefix, certs in (("valid", good), ("invalid", bad)):
            for name, c in certs.items():
                path = out / f"{prefix}_linkage_{name}.json"
                path.write_text(json.dumps(c, indent=1) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
