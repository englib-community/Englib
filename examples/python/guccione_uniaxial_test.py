#!/usr/bin/env python3
"""The uniaxial fibre test of a cardiac mechanics code, against the exact incompressible answer.

A block of Guccione material (the parameters of problem 1 of the benchmark of Land et al. 2015)
is stretched along its fibres, its lateral faces free. For an incompressible material the
deformation is homogeneous and the nominal stress has a closed form, proved in
`Englib/Biomedical/Guccione.lean`. Many codes enforce incompressibility only approximately, with
a volumetric penalty kappa (J - 1): this example plays such a code, solving for the lateral
stretch at each fibre stretch. With kappa = 10^4 kPa its stresses are within 10^-3 kPa of the
exact ones; with kappa = 10 kPa (J reaches 1.024) they are not, and the checker refuses them. A
second certificate adds the active tension of problem 3 (60 kPa).

Usage:
    python3 guccione_uniaxial_test.py            # check, print a summary
    python3 guccione_uniaxial_test.py --write    # also refresh examples/certificates/

Question: Does my mechanics code give the exact uniaxial response of an incompressible myocardium
law?
Topic: Biotechnology and health
"""

from __future__ import annotations

import json
import math
import sys

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, LAND_2015_GUCCIONE, check, guccione_uniaxial_certificate,
                         guccione_uniaxial_stress)

MATERIAL = LAND_2015_GUCCIONE["problem-1"]
#: Active tension of problem 3 of Land et al. (2015), kPa.
ACTIVE_TENSION = 60
STRETCHES = [1.02, 1.05, 1.1, 1.15]
#: Largest accepted difference, kPa.
TOLERANCE = 1e-3


def penalty_code(lam: float, kappa: float, active: float = 0) -> float:
    """Nominal fibre stress of a quasi-incompressible code: T = dW/dE + T_a e1e1
    + kappa (J - 1) J C^-1, the lateral stretch m found by bisection so that T_22 = 0."""
    C, bf, bt, _ = MATERIAL

    def stress(m):
        e1, e2 = (lam * lam - 1) / 2, (m * m - 1) / 2
        eq = math.exp(bf * e1 ** 2 + 2 * bt * e2 ** 2)
        j = lam * m * m
        vol = kappa * (j - 1) * j
        return C * eq * bf * e1 + active + vol / lam ** 2, C * eq * bt * e2 + vol / m ** 2

    lo, hi = 0.3, 1.5
    for _ in range(200):
        mid = (lo + hi) / 2
        lo, hi = (lo, mid) if stress(mid)[1] > 0 else (mid, hi)
    return lam * stress((lo + hi) / 2)[0]


def certificate(kappa: float, active: float | None = None) -> dict:
    pts = [(lam, penalty_code(lam, kappa, active or 0)) for lam in STRETCHES]
    return guccione_uniaxial_certificate(
        material=MATERIAL, points=pts, tolerance=TOLERANCE, active_tension=active,
        solver=f"quasi-incompressible penalty, kappa = {kappa:g} kPa (example)")


def main() -> int:
    for lam in STRETCHES:
        print(f"  stretch {lam}: exact {guccione_uniaxial_stress(lam, *MATERIAL):.6f} kPa, "
              f"penalty 1e4 {penalty_code(lam, 1e4):.6f}, penalty 10 {penalty_code(lam, 10):.6f}")
    good = {"guccione_uniaxial_land": certificate(1e4),
            "guccione_uniaxial_active": certificate(1e4, ACTIVE_TENSION)}
    bad = {"guccione_uniaxial_soft_penalty": certificate(10)}
    results = check(list(good.values()) + list(bad.values()))
    for name, r in zip(list(good) + list(bad), results):
        print(f"  {name}: {'OK' if r.ok else 'refused'}: {r.summary[:220]}")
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
