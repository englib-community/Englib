#!/usr/bin/env python3
"""Prove that a part can be taken out of a two-part mould: no undercut, with a draft.

**A slab with drafted sides.** A block of 20 × 20 mm at its ends and 22 × 22 mm at its middle, 10 mm
thick, to be moulded with the parting plane at its middle (z = 5 mm) and the mould pulled along
z. Each side face is tilted by 1/5 from the vertical (11.3°: a sine of 0.196), the upper ones narrow
upwards and the lower ones narrow downwards, so each half of the mould can be lifted away. The
checker verifies, with whole numbers only:

* the 20 triangles make a closed oriented surface (each edge once in each sense) of a positive
  volume (3 440 mm³);
* every triangle is wholly above or wholly below the parting plane, faces up in the upper half
  and down in the lower half, and its sine with the pull direction is at least that of 2°.

It refuses the same part with vertical sides (no draft), with a waist (the upper half widens
upwards: an undercut), with a triangle missing (not closed), with the triangles in the other order
(a negative volume), and with the plane of parting through a side face; each with its triangle.

The check does not look for a surface that crosses itself, and it says nothing about wall
thickness, ribs or shrinkage.

Usage:
    python3 mold_part.py            # build, check, print a summary
    python3 mold_part.py --write    # also refresh examples/certificates/

Question: Can a part be taken out of a two-part mould, and is every face drafted?
Topic: Machines and mechanical parts
"""

from __future__ import annotations

import json
import sys

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, mold_part_certificate


def slab(end: float = 10.0, middle: float = 11.0, height: float = 10.0):
    """A square slab: rings of corners at the bottom, the middle and the top, with half-sides
    `end`, `middle`, `end` (mm); 20 triangles, counter-clockwise as seen from outside."""
    rings = [(0.0, end), (height / 2, middle), (height, end)]
    corners = ((-1, -1), (1, -1), (1, 1), (-1, 1))
    verts = [(sx * h, sy * h, z) for z, h in rings for sx, sy in corners]
    tris = [(0, 2, 1), (0, 3, 2)]                      # the bottom, seen from below
    for r in (0, 4):                                    # the two rows of side faces
        for k in range(4):
            a, b = r + k, r + (k + 1) % 4
            tris += [(a, b, b + 4), (a, b + 4, a + 4)]
    tris += [(8, 9, 10), (8, 10, 11)]                  # the top
    return verts, tris


def certificate(verts, tris, parting: float = 5.0, degrees: float = 2.0) -> dict:
    return mold_part_certificate(verts, tris, pull=(0, 0, 1), parting_point=(0, 0, parting),
                                 min_draft_degrees=degrees)


def main() -> int:
    verts, tris = slab()
    flat, flat_tris = slab(end=11.0)
    waist, waist_tris = slab(end=11.0, middle=10.0)
    good = {"": certificate(verts, tris)}
    bad = {
        "no_draft": certificate(flat, flat_tris),
        "undercut": certificate(waist, waist_tris),
        "open": certificate(verts, tris[:-1]),
        "inside_out": certificate(verts, [(a, c, b) for a, b, c in tris]),
        "straddles": certificate(verts, tris, parting=3.0),
    }
    results = check(list(good.values()) + list(bad.values()))
    ok_all = True
    for name, res in zip(["slab"] + list(bad), results):
        print(f"{name:12s} {res.verdict if res.ok else 'REJECTED: ' + str(res.error)}")
        ok_all &= res.ok == (name == "slab")
    if "--write" in sys.argv:
        out = ENGLIB_HOME / "examples" / "certificates"
        (out / "valid_mold_part.json").write_text(json.dumps(good[""], indent=1) + "\n")
        for name, cert in bad.items():
            (out / f"invalid_mold_part_{name}.json").write_text(json.dumps(cert, indent=1) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
