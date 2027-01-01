#!/usr/bin/env python3
"""Does the heat sink keep the chip cool? A proved range for its temperature, with cooling by air.

An aluminium heat sink with six straight fins cools a chip of 5 W. A fan blows air at 25 °C.

* The base is 48 mm × 24 mm and 4 mm thick. The fins are 4 mm thick, 16 mm high and 24 mm long, one
  every 8 mm.
* The chip covers the whole bottom of the base, and its heat enters evenly.
* Conductivity 0.2 W/(mm K), typical of an aluminium alloy.
* The film coefficient, how well the air takes the heat away, is 50 W/(m² K) on every face in the
  air. This is an assumption: it stands for a fan, and in reality it changes from place to place.

By symmetry one piece is modelled: half a fin, half a gap and half the length. Nothing is at a given
temperature: all the heat leaves through the air. Linear finite elements on tetrahedra give the
temperature. The number wanted is the average temperature of the bottom, where the chip is.

Results:
* proved: for the true solution of the model, whatever it is, that average lies in a narrow range
  which the checker verifies.
* refused: the same claim with the air 5 degrees warmer.

This says nothing about a real heat sink: the film coefficient must be measured.

Usage:
    python3 heat_sink.py            # build, check, print a summary
    python3 heat_sink.py --write    # also refresh examples/certificates/

Topic: How wrong can a computer model be?
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, check, read_fraction, tet_error_certificate, tet_fem,
                         tet_film, tet_goal, tet_grid, tet_spread)

FIN, PITCH = 4, 8         # mm, thickness of a fin and distance from one to the next
FINS = 6
LENGTH = 24               # mm
BASE, HIGH = 4, 20        # mm, thickness of the base, and height with the fins
POWER = 5                 # W
CONDUCTIVITY = F(1, 5)    # W/(mm K)
FILM = F(50, 10 ** 6)     # W/(mm² K)
AIR = 25                  # °C
STEP = 2                  # mm, size of the cubes


def model():
    """One piece of the heat sink: its mesh, the faces on the chip and the faces in the air."""
    def lines(length):
        return [F(v) for v in range(0, length + 1, STEP)]
    xs, ys, zs = lines(PITCH // 2), lines(LENGTH // 2), lines(HIGH)
    nodes, tets, surface = tet_grid(xs, ys, zs,
                                    lambda i, j, k: xs[i] < F(FIN, 2) or zs[k] < BASE)

    def corners(face):
        return [nodes[nd] for j, nd in enumerate(tets[face[0]]) if j != face[1]]

    def on(face, axis, value):
        return all(p[axis] == value for p in corners(face))
    chip = [x for x in surface if on(x, 2, 0)]
    cut = [x for x in surface if on(x, 0, 0) or on(x, 0, PITCH // 2) or on(x, 1, 0)]
    air = [x for x in surface if x not in set(chip) | set(cut)]
    return dict(nodes=nodes, tetrahedra=tets), chip, air


def main() -> int:
    mesh, chip, air = model()
    pieces = 4 * FINS                                # two halves of a fin, two of the length
    problem = dict(mesh, a=CONDUCTIVITY, f=0, fixed=[],
                   inflow=tet_spread(faces=chip, total=F(POWER, pieces), **mesh),
                   exchange=tet_film(faces=air, film=FILM, outside=AIR, **mesh))
    cert = tet_error_certificate(U=tet_fem(**problem), **problem)
    cert = tet_goal(cert, face_weight=tet_spread(faces=chip, total=1, **mesh))
    verdict = check([cert])[0]
    lo, hi = (float(read_fraction(cert["goal"][e])) for e in ("lo", "hi"))
    print(f"{len(cert['tetrahedra'])} tetrahedra: average temperature under the chip in "
          f"[{lo:.3f}, {hi:.3f}] °C, {'proved' if verdict.ok else 'REFUSED'}")
    if not verdict.ok:
        print("   ", verdict.error)
    warm = dict(cert, exchange=[dict(e, outside=AIR + 5) for e in cert["exchange"]])
    wrong = check([warm])[0]
    print(f"the same claim with air at {AIR + 5} °C: "
          f"{'accepted (wrong!)' if wrong.ok else 'refused, as it should be'}")
    if "--write" in sys.argv:
        folder = ENGLIB_HOME / "examples" / "certificates"
        for name, c in (("valid_tet_error_heat_sink", cert),
                        ("invalid_tet_error_heat_sink_warm_air", warm)):
            (folder / f"{name}.json").write_text(
                json.dumps(c) + "\n")
    return 0 if verdict.ok and not wrong.ok else 1


if __name__ == "__main__":
    sys.exit(main())
