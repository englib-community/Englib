#!/usr/bin/env python3
"""What are the area, centroid and second moments of these cross-sections, exactly?

Sections bounded by polygons, with holes: an I-section made of plates, a hollow rectangular
tube, an unequal angle (whose product of inertia is not zero) and a box with two openings. All
dimensions are invented. Units: mm.

The values are computed exactly from the corners; the Lean checker computes them again, checks
that each ring is simple, that the rings do not touch and that the holes are inside the outer
ring, and compares. Wrong variants are refused with the exact value: a second moment taken from
the thin-wall approximation, a hole that sticks out, a ring that crosses itself, a hole listed
the wrong way round and a wrong centroid.

Usage:
    python3 polygon_section.py            # build, check, print a summary
    python3 polygon_section.py --write    # also refresh examples/certificates/

Topic: Beams, columns, frames and trusses
"""

from __future__ import annotations

import json
import sys
from copy import deepcopy
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, polygon_section_certificate

# An I-section: flanges 200 x 15, web 270 x 9 (height 300).
B, H, TF, TW = 200, 300, 15, 9
I_SECTION = [(-B / 2, 0), (B / 2, 0), (B / 2, TF), (TW / 2, TF), (TW / 2, H - TF),
             (B / 2, H - TF), (B / 2, H), (-B / 2, H), (-B / 2, H - TF), (-TW / 2, H - TF),
             (-TW / 2, TF), (-B / 2, TF)]
# A hollow tube 150 x 100, walls 8 thick.
TUBE = [(0, 0), (150, 0), (150, 100), (0, 100)]
TUBE_HOLE = [(8, 8), (142, 8), (142, 92), (8, 92)]
# An unequal angle 120 x 80 x 10.
ANGLE = [(0, 0), (80, 0), (80, 10), (10, 10), (10, 120), (0, 120)]
# A box 400 x 300 with two openings.
BOX = [(0, 0), (400, 0), (400, 300), (0, 300)]
BOX_HOLES = [[(20, 20), (180, 20), (180, 280), (20, 280)],
             [(220, 20), (380, 20), (380, 280), (220, 280)]]


def changed(cert, key, value):
    c = deepcopy(cert)
    c[key] = value
    return c


def main() -> int:
    tube = polygon_section_certificate(TUBE, [TUBE_HOLE])
    good = {"section_i": polygon_section_certificate(I_SECTION),
            "section_tube": tube,
            "section_angle": polygon_section_certificate(ANGLE),
            "section_box": polygon_section_certificate(BOX, BOX_HOLES)}
    # thin-wall approximation of the tube's Iy: walls on the mid-lines
    t, b, h = 8, 150 - 8, 100 - 8
    thin = F(t * h ** 3, 12) * 2 + 2 * (b * t) * F(h, 2) ** 2
    bad = {
        "section_thin_wall": changed(tube, "Iy", {"num": thin.numerator, "den": thin.denominator}),
        "section_hole_out": polygon_section_certificate(TUBE, [[(8, 8), (160, 8), (160, 92),
                                                                (8, 92)]]),
        "section_crossing": changed(tube, "outer", [tube["outer"][k] for k in (0, 1, 3, 2)]),
        "section_hole_turn": changed(tube, "holes", [tube["holes"][0][::-1]]),
        "section_centroid": changed(tube, "centroid", [{"num": 0, "den": 1},
                                                       {"num": 0, "den": 1}]),
    }
    results = check(list(good.values()) + list(bad.values()))
    names = list(good) + [f"(should fail) {k}" for k in bad]
    ok_all = True
    for name, res in zip(names, results):
        print(f"{name:34s} {res.summary.split(';')[0] if res.ok else 'REFUSED: ' + str(res.error)}")
        ok_all &= res.ok != name.startswith("(should fail)")
    if "--write" in sys.argv:
        out = ENGLIB_HOME / "examples" / "certificates"
        for prefix, certs in (("valid", good), ("invalid", bad)):
            for name, c in certs.items():
                (out / f"{prefix}_{name}.json").write_text(json.dumps(c, indent=1) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
