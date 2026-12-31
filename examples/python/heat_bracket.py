#!/usr/bin/env python3
"""How hot does the chip get? A proved range for a temperature in a solid part, in 3D.

A power chip sits on the upright leg of an L-shaped aluminium bracket. The foot of the bracket is
screwed to a cooled plate at 40 °C. The heat flows from the chip through the bracket to the plate.

* The bracket: 40 mm wide; the foot is 30 mm long and 5 mm thick; the upright leg stands on one
  end of the foot, is 5 mm thick and reaches 30 mm above the plate.
* The chip: 10 mm × 10 mm on the outside of the upright leg, in the middle of the width, from
  15 mm to 25 mm above the plate; 10 W, spread evenly.
* Conductivity 0.2 W/(mm K), typical of an aluminium alloy.
* Every other surface is insulated. Air would cool the bracket a little, so this leaves out
  something that helps.

By symmetry only half of the width is modelled. Linear finite elements on tetrahedra give the
temperature. The number wanted is the average temperature of the bracket under the chip.

Results:
* proved: for the true solution of the model, whatever it is, that average lies in a range the
  checker verifies: a few degrees wide with cubes of 5 mm, narrower with cubes of 2.5 mm.
* refused: a claim that the coarse mesh gives this average to a tenth of a degree.

The model is a simplification (perfect contact with the plate, no air, a constant conductivity).
This says nothing about a real bracket or its safety.

Usage:
    python3 heat_bracket.py            # build, check, print a summary
    python3 heat_bracket.py --write    # also refresh examples/certificates/

Topic: How wrong can a computer model be?
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, check, read_fraction, tet_error_certificate, tet_fem,
                         tet_goal, tet_grid, tet_spread)

HALF = 20                 # mm, half of the width (x from the middle plane to the side)
LONG, HIGH = 30, 30       # mm, length of the foot (y) and height of the upright leg (z)
THICK = 5                 # mm, thickness of both legs
CHIP_HALF = 5             # mm, half of the chip's width
CHIP = (15, 25)           # mm, the chip's lower and upper edge above the plate
POWER = 10                # W, the whole chip
CONDUCTIVITY = F(1, 5)    # W/(mm K)
PLATE = 40                # °C
MESHES = {"coarse": F(5), "fine": F(5, 2)}    # mm, size of the cubes


def model(h):
    """The mesh of half of the bracket with cubes of size ``h``, and the faces under the chip."""
    def lines(length):
        return [h * i for i in range(int(length / h) + 1)]
    xs, ys, zs = lines(HALF), lines(LONG), lines(HIGH)
    nodes, tets, surface = tet_grid(xs, ys, zs,
                                    lambda i, j, k: ys[j] < THICK or zs[k] < THICK)

    def corners(face):
        return [nodes[nd] for j, nd in enumerate(tets[face[0]]) if j != face[1]]
    foot = [x for x in surface if all(p[2] == 0 for p in corners(x))]
    chip = [x for x in surface if all(p[1] == 0 and p[0] <= CHIP_HALF and CHIP[0] <= p[2] <= CHIP[1]
                                      for p in corners(x))]
    return dict(nodes=nodes, tetrahedra=tets), foot, chip


def certificate(h):
    """The certificate for cubes of size ``h``, with the average temperature under the chip."""
    mesh, foot, chip = model(h)
    problem = dict(mesh, a=CONDUCTIVITY, f=0, fixed=[{"faces": foot, "value": PLATE}],
                   inflow=tet_spread(faces=chip, total=F(POWER, 2), **mesh))
    cert = tet_error_certificate(U=tet_fem(**problem), **problem)
    return tet_goal(cert, face_weight=tet_spread(faces=chip, total=1, **mesh))


def main() -> int:
    ok = True
    out = {}
    for name, h in MESHES.items():
        cert = out[name] = certificate(h)
        verdict = check([cert])[0]
        ok &= verdict.ok
        lo, hi = (float(read_fraction(cert["goal"][e])) for e in ("lo", "hi"))
        print(f"{name:7} {len(cert['tetrahedra']):6} tetrahedra: average temperature under the "
              f"chip in [{lo:.2f}, {hi:.2f}] °C, {'proved' if verdict.ok else 'REFUSED'}")
        if not verdict.ok:
            print("   ", verdict.error)
    coarse = out["coarse"]
    lo, hi = (read_fraction(coarse["goal"][e]) for e in ("lo", "hi"))
    middle = round((lo + hi) / 2, 2)
    narrow = dict(coarse, goal=dict(coarse["goal"], lo=str(middle - F(1, 20)),
                                    hi=str(middle + F(1, 20))))
    verdict = check([narrow])[0]
    ok &= not verdict.ok
    print(f"claimed to a tenth of a degree on the coarse mesh: "
          f"{'accepted (wrong!)' if verdict.ok else 'refused, as it should be'}")
    if "--write" in sys.argv:
        folder = ENGLIB_HOME / "examples" / "certificates"
        for name, cert in (("valid_tet_error_bracket", coarse),
                           ("invalid_tet_error_bracket_range", narrow)):
            (folder / f"{name}.json").write_text(
                json.dumps(cert) + "\n")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
