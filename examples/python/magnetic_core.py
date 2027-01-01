#!/usr/bin/env python3
"""How much energy does an electromagnet with saturated steel hold? A proved range.

A steel core in the shape of a window carries a coil on one leg and has an air gap of 2 mm in the
other. The program looks at a cross-section, and at its upper half only: the lower half is the same.
The legs are 20 mm wide, the window is 20 mm wide and 80 mm high, and the coil fills it on one side
and lies along the outside of the leg on the other. The edge of the air box is a line of flux.

The magnetisation curve is made up, with values of a usual size for steel sheet: it bends at about
1.5 T. It is not a measured one. The current density is 8 A/mm² in the 10 mm wide outer half of the
coil, which puts parts of the steel above 2 T, far into saturation.

Linear finite elements give the magnetic potential. The number wanted is the co-energy of the field
per meter of depth, from which the flux of the coil and the force on the gap are found.

Results:
* proved: for the true field, whatever it is, the co-energy lies in a range which the checker
  verifies, with the saturation of the steel in the model.
* refused: the same field as the answer for 5 % more current.
* for comparison: with steel that never saturates, the computed co-energy is about a third above
  this range.

This says nothing about a real device: the curve must be measured, and a real core has an end.

Usage:
    python3 magnetic_core.py            # build, check, print a summary
    python3 magnetic_core.py --write    # also refresh examples/certificates/

Topic: How wrong can a computer model be?
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, VACUUM_RELUCTIVITY, check, linear_material, magnetic_curve,
                         read_fraction, tri_grid, tri_law_certificate, tri_law_fem)

#: Flux density in T and field strength in A/m: made up, of a usual size.
CURVE = [(F(1, 5), 40), (F(1, 2), 60), (F(4, 5), 80), (1, 110), (F(6, 5), 180), (F(7, 5), 420),
         (F(3, 2), 900), (F(8, 5), 2200), (F(17, 10), 5000), (F(9, 5), 10000), (F(19, 10), 20000),
         (2, 40000), (F(11, 5), 150000), (F(5, 2), 380000)]
CURRENT = 8 * 10 ** 6     # A/m², in the outer part of the coil
MORE = F(21, 20)          # the wrong claim: 5 % more current
STEP = 5                  # mm, size of the squares away from the gap
X = (0, 20, 30, 50, 70, 90, 100, 120)        # mm: air, coil, leg, window, leg, air
Y = (0, 1, 20, 40, 60, 80)                   # mm: half the gap, the window, the yoke, air


def lines(marks):
    """Grid lines through the marks, at most ``STEP`` apart, in meters."""
    out = [F(marks[0])]
    for a, b in zip(marks, marks[1:]):
        n = -(-(b - a) // STEP)
        out += [a + F((b - a) * j, n) for j in range(1, n + 1)]
    return [v / 1000 for v in out]


def model(steel):
    """The upper half of the core with its coil and the air around it."""
    nodes, triangles, edge = tri_grid(lines(X), lines(Y))
    material, current = [], []
    for t in triangles:
        x, y = (1000 * sum(nodes[n][j] for n in t) / 3 for j in (0, 1))
        window = 50 < x < 70 and y < 40
        gap = 70 < x < 90 and y < 1
        material.append(int(30 < x < 90 and y < 60 and not window and not gap))
        # The same current goes up through 10 mm and comes back down through 20 mm.
        current.append(CURRENT if 20 < x < 30 and y < 40 else -CURRENT / F(2) if window else 0)
    cut = [(k, i) for k, i in edge
           if nodes[triangles[k][i]][1] == nodes[triangles[k][(i + 1) % 3]][1] == 0]
    return dict(nodes=nodes, triangles=triangles, material=material, f=0, f_cells=current,
                materials=[linear_material(VACUUM_RELUCTIVITY), steel],
                fixed=sorted(set(edge) - set(cut)))


def main() -> int:
    steel = magnetic_curve(CURVE)
    problem = model(steel)
    cert = tri_law_certificate(U=tri_law_fem(**problem), **problem)
    verdict = check([cert])[0]
    low, high = (-float(read_fraction(cert["energy"][e])) for e in ("hi", "lo"))
    print(f"{len(cert['triangles'])} triangles: the co-energy is in [{low:.1f}, {high:.1f}] J/m, "
          f"{'proved' if verdict.ok else 'REFUSED'}")
    if not verdict.ok:
        print("   ", verdict.error)
    more = dict(cert, fCells=[str(read_fraction(v) * MORE) for v in cert["fCells"]])
    wrong = check([more])[0]
    print("the same field for 5 % more current: "
          f"{'accepted (wrong!)' if wrong.ok else 'refused, as it should be'}")
    # Steel that stays as good as it is at its best.
    plain = model(linear_material(min(v for _, v in steel["knots"])))
    other = tri_law_certificate(U=tri_law_fem(**plain), **plain)
    print("with steel that never saturates, the computed co-energy would be "
          f"{-float(read_fraction(other['energy']['hi'])):.1f} J/m")
    if "--write" in sys.argv:
        folder = ENGLIB_HOME / "examples" / "certificates"
        for name, c in (("valid_nonlinear_tri_magnetic_core", cert),
                        ("invalid_nonlinear_tri_more_current", more)):
            (folder / f"{name}.json").write_text(json.dumps(c) + "\n")
    return 0 if verdict.ok and not wrong.ok else 1


if __name__ == "__main__":
    sys.exit(main())
