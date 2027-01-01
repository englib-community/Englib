#!/usr/bin/env python3
"""How hot is the middle of a steel support? The conductivity changes with the temperature.

A square steel bar holds a hot part. One end is at 620 °C, the other is screwed to a cooled plate
at 20 °C. The air around the bar, at 30 °C, takes some heat away. A sensor is planned in the middle
of the bar: what average temperature will that stretch have?

* The bar: 60 mm long, 20 mm × 20 mm. By symmetry only a quarter of the section is modelled.
* Steel conducts less when it is hot: here 54 W/(m K) at 20 °C, 47 at 200 °C, 40 at 400 °C, 34 at
  600 °C and 27 at 800 °C, with straight lines in between. These are rounded values typical of
  carbon steel; use measured ones for a real part.
* Film coefficient of the air: 20 W/(m² K).

Linear finite elements on tetrahedra give the temperature. The number wanted is the average over
the 10 mm in the middle.

Results:
* proved: for every solution of the model, that average lies in a range the checker verifies.
* refused: the answer of the usual shortcut, a constant conductivity (the one at 20 °C). It is
  about 35 degrees too high, far outside the proved range.

The model is a simplification (perfect contact at both ends, no radiation, a constant film
coefficient). This says nothing about a real support or its safety.

Usage:
    python3 hot_support.py            # build, check, print a summary
    python3 hot_support.py --write    # also refresh examples/certificates/

Topic: How wrong can a computer model be?
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, check, read_fraction, tet_film, tet_grid, tet_law_certificate,
                         tet_law_fem, tet_law_goal)

LONG, HALF = 60, 10                 # mm, length of the bar and half of its width
MIDDLE = (25, 35)                   # mm, the stretch whose average is wanted
HOT, COLD, AIR = 620, 20, 30        # °C
FILM = F(20, 10 ** 6)               # W/(mm² K)
STEEL = [(20, F(54, 1000)), (200, F(47, 1000)), (400, F(40, 1000)), (600, F(34, 1000)),
         (800, F(27, 1000))]        # °C, W/(mm K)
MESHES = {"coarse": F(5), "fine": F(5, 2)}    # mm, size of the cubes


def certificate(h, steel):
    """The certificate for cubes of size ``h``, with the average temperature in the middle."""
    def lines(length):
        return [h * i for i in range(int(length / h) + 1)]
    nodes, tets, surface = tet_grid(lines(LONG), lines(HALF), lines(HALF))

    def on(axis, value):
        return [x for x in surface if all(nodes[nd][axis] == value
                                          for j, nd in enumerate(tets[x[0]]) if j != x[1])]
    problem = dict(nodes=nodes, tetrahedra=tets, materials=[steel], material=[0] * len(tets), f=0,
                   fixed=[{"faces": on(0, 0), "value": HOT}, {"faces": on(0, LONG), "value": COLD}],
                   exchange=tet_film(nodes, tets, on(1, HALF) + on(2, HALF), FILM, AIR))
    cert = tet_law_certificate(U=tet_law_fem(**problem), **problem)
    volume = (MIDDLE[1] - MIDDLE[0]) * HALF * HALF
    return tet_law_goal(cert, weight=[
        F(1, volume) if all(MIDDLE[0] <= nodes[nd][0] <= MIDDLE[1] for nd in t) else 0
        for t in tets])


def ends(cert):
    return [read_fraction(cert["goal"][e]) for e in ("lo", "hi")]


def main() -> int:
    ok = True
    out = {}
    for name, h in MESHES.items():
        cert = out[name] = certificate(h, STEEL)
        verdict = check([cert])[0]
        ok &= verdict.ok
        lo, hi = map(float, ends(cert))
        print(f"{name:7} {len(cert['tetrahedra']):6} tetrahedra: average temperature in the middle "
              f"in [{lo:.1f}, {hi:.1f}] °C, {'proved' if verdict.ok else 'REFUSED'}")
        if not verdict.ok:
            print("   ", verdict.error)
    # The shortcut: the conductivity at 20 °C everywhere.
    lo, hi = ends(certificate(MESHES["coarse"], STEEL[:1]))
    shortcut = round((lo + hi) / 2, 1)
    lo, hi = ends(out["fine"])
    print(f"with a constant conductivity: {float(shortcut):.1f} °C, "
          f"{'inside' if lo <= shortcut <= hi else 'outside'} the proved range")
    ok &= not lo <= shortcut <= hi
    claim = dict(out["coarse"], goal=dict(out["coarse"]["goal"], lo=str(shortcut - 1),
                                          hi=str(shortcut + 1)))
    verdict = check([claim])[0]
    ok &= not verdict.ok
    print(f"claimed as the answer within one degree: "
          f"{'accepted (wrong!)' if verdict.ok else 'refused, as it should be'}")
    if "--write" in sys.argv:
        folder = ENGLIB_HOME / "examples" / "certificates"
        for name, cert in (("valid_nonlinear_tet_support", out["coarse"]),
                           ("invalid_nonlinear_tet_support_constant", claim)):
            (folder / f"{name}.json").write_text(json.dumps(cert) + "\n")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
