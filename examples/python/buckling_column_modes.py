#!/usr/bin/env python3
"""Where do the first three buckling loads of a column lie? A straight column, pinned at both
ends, 1 m long, bending stiffness EI = 1 kN·m², under an axial load of 1 kN (the reference
load). It is cut into 8 beam elements (cubic shapes). The checker proves, with exact fractions,
in which range each of the first three buckling factors of this model lies, and that the column
is stable up to the factor 9. It also proves that the computed buckled shapes are close to the
true shapes of the model (MAC, weighted by the stiffness).

For a pinned column, Euler's formula gives the factors π², 4π², 9π² (about 9.87, 39.5 and 88.8).
The beam elements give values a little above these, and the error grows with the mode number.
The certificate is about the model with 8 elements, not about the real column. All data are
invented.

Usage:
    python3 buckling_column_modes.py            # build, check, print a summary
    python3 buckling_column_modes.py --write    # also refresh examples/certificates/

Topic: Beams, columns, frames and trusses
"""

from __future__ import annotations

import json
import math
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, buckling_brackets, buckling_certificate,
                         buckling_shapes, check)

EI = F(1)                 # bending stiffness, kN·m²
LENGTH = F(1)             # m
ELEMENTS = 8
REF_LOAD = F(1)           # kN, axial compression
FACTOR = F(9)             # claimed stable up to this load factor
COUNT = 3                 # how many buckling factors to locate


def beam_matrices():
    """Stiffness K and geometric stiffness KG (for the reference load) of the column. Unknowns:
    the slope at node 0, then deflection and slope at nodes 1 … 7, then the slope at node 8
    (the deflection is 0 at both pinned ends)."""
    h = LENGTH / ELEMENTS
    ke = [[12, 6 * h, -12, 6 * h], [6 * h, 4 * h * h, -6 * h, 2 * h * h],
          [-12, -6 * h, 12, -6 * h], [6 * h, 2 * h * h, -6 * h, 4 * h * h]]
    ge = [[36, 3 * h, -36, 3 * h], [3 * h, 4 * h * h, -3 * h, -h * h],
          [-36, -3 * h, 36, -3 * h], [3 * h, -h * h, -3 * h, 4 * h * h]]
    nfull = 2 * (ELEMENTS + 1)
    Kf = [[F(0)] * nfull for _ in range(nfull)]
    Gf = [[F(0)] * nfull for _ in range(nfull)]
    for e in range(ELEMENTS):
        dofs = [2 * e, 2 * e + 1, 2 * e + 2, 2 * e + 3]
        for a in range(4):
            for b in range(4):
                Kf[dofs[a]][dofs[b]] += EI / h ** 3 * ke[a][b]
                Gf[dofs[a]][dofs[b]] += REF_LOAD / (30 * h) * ge[a][b]
    keep = [d for d in range(nfull) if d not in (0, 2 * ELEMENTS)]
    return ([[Kf[i][j] for j in keep] for i in keep], [[Gf[i][j] for j in keep] for i in keep])


K, KG = beam_matrices()
CLAIMS = buckling_brackets(K, KG, COUNT, rel=0.001)
SHAPES = buckling_shapes(K, KG, COUNT)
GOOD = {"buckling_column_modes": buckling_certificate(K=K, KG=KG, factor=FACTOR, modes=CLAIMS),
        "buckling_column_shapes": buckling_certificate(K=K, KG=KG, factor=FACTOR,
                                                       modes=SHAPES)}
# Claiming the second buckling factor lies where the first one is: refused.
_bad_claims = [CLAIMS[0], (2, CLAIMS[0][1], CLAIMS[0][2])]
# A shape spoiled by mixing in the second shape, still claiming the same MAC: refused.
_k, _lo, _hi, _v, _mac = SHAPES[0]
_spoiled = [a + F(1, 5) * b for a, b in zip(_v, SHAPES[1][3])]
BAD = {"buckling_column_modes_wrong": buckling_certificate(K=K, KG=KG, factor=FACTOR,
                                                           modes=_bad_claims),
       "buckling_column_shapes_spoiled": buckling_certificate(
           K=K, KG=KG, factor=FACTOR, modes=[(_k, _lo, _hi, _spoiled, _mac)])}


def main() -> int:
    print("mode   proved range            Euler (exact column)")
    for k, lo, hi in CLAIMS:
        print(f"{k:4d}   [{float(lo):8.4f}, {float(hi):8.4f})   {(k * math.pi) ** 2:8.4f}")
    print("\nshape  range                   proved MAC")
    for k, lo, hi, _, mac in SHAPES:
        print(f"{k:4d}   [{float(lo):8.4f}, {float(hi):8.4f})   {float(mac):.12f}")
    print()
    results = check(list(GOOD.values()) + list(BAD.values()))
    names = list(GOOD) + [f"(should fail) {k}" for k in BAD]
    ok_all = True
    for name, res in zip(names, results):
        print(f"{name:45s} {res.verdict if res.ok else 'REFUSED: ' + str(res.error)}")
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
