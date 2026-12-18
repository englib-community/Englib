#!/usr/bin/env python3
"""Unit test of a material routine for the Guccione law of passive myocardium.

A cardiac mechanics code evaluates the passive second Piola-Kirchhoff stress at its quadrature
points. This example plays that routine at a few deformations (fibre stretch, cross-fibre
compression, fibre-sheet shear, a mixed one) with the parameters of problem 1 of the benchmark
of Land et al. (2015) and writes the points as a certificate; the checker recomputes the stress
of the law exactly, with proved bounds of the exponential. A routine that writes the shear part
of Q with engineering shear strains (gamma = 2 E_12), a common slip, gives shear stresses four
times too large and is refused.

Usage:
    python3 guccione_material_test.py            # check, print a summary
    python3 guccione_material_test.py --write    # also refresh examples/certificates/

Question: Does my material routine give the stress of the Guccione law?
Topic: Biotechnology and health
"""

from __future__ import annotations

import json
import math
import sys

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, LAND_2015_GUCCIONE, check, guccione_stress,
                         guccione_stress_certificate)

#: Deformation gradients in fibre coordinates (e1 fibre, e2 sheet, e3 sheet-normal).
GRADIENTS = [
    [[1.1, 0, 0], [0, 1 / math.sqrt(1.1), 0], [0, 0, 1 / math.sqrt(1.1)]],
    [[1, 0, 0], [0, 0.9, 0], [0, 0, 1 / 0.9]],
    [[1, 0.1, 0], [0, 1, 0], [0, 0, 1]],
    [[1.05, 0.03, -0.02], [0.01, 0.98, 0.04], [0, -0.03, 0.97]],
]


def engineering_shear_routine(F, C, bf, bt, bfs):
    """The routine with the slip: Q uses gamma_ij = 2 E_ij for the shear terms."""
    E = [[(sum(F[k][i] * F[k][j] for k in range(3)) - (1 if i == j else 0)) / 2
          for j in range(3)] for i in range(3)]
    B = [[bf if i == 0 and j == 0 else bfs if i == 0 or j == 0 else bt for j in range(3)]
         for i in range(3)]
    g = [[E[i][j] * (1 if i == j else 2) for j in range(3)] for i in range(3)]
    Q = sum(B[i][j] * g[i][j] ** 2 for i in range(3) for j in range(3))
    eQ = math.exp(Q)
    S = [[C * eQ * B[i][j] * g[i][j] * (1 if i == j else 2) for j in range(3)] for i in range(3)]
    return S, C / 2 * (eQ - 1)


def certificate(routine) -> dict:
    material = LAND_2015_GUCCIONE["problem-1"]
    points = [(F, *routine(F, *material)) for F in GRADIENTS]
    return guccione_stress_certificate(material=material, points=points, tolerance=1e-9,
                                       solver="example material routine (kPa)")


def main() -> int:
    good = {"guccione_stress_land_problem1": certificate(guccione_stress)}
    bad = {"guccione_stress_engineering_shear": certificate(engineering_shear_routine)}
    results = check(list(good.values()) + list(bad.values()))
    for name, r in zip(list(good) + list(bad), results):
        print(f"  {name}: {'OK' if r.ok else 'refused'}: {r.summary[:200]}")
    ok = all(r.ok for r in results[:len(good)]) and not any(r.ok for r in results[len(good):])
    if "--write" in sys.argv:
        out = ENGLIB_HOME / "examples" / "certificates"
        for name, c in good.items():
            (out / f"valid_{name}.json").write_text(json.dumps(c) + "\n")
        for name, c in bad.items():
            (out / f"invalid_{name}.json").write_text(json.dumps(c) + "\n")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
