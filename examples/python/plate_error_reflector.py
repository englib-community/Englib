#!/usr/bin/env python3
"""How wrong can a finite element neutron flux be in a plate of two materials? One-group
diffusion with a fixed source: a fuel region (0 ≤ x ≤ 30 cm) next to a reflector
(30 ≤ x ≤ 60 cm). By symmetry only a quarter is modelled: the cut edges x = 0 and y = 0 have no
net flow across them ("insulated"), and the flux is 0 on the outer edges. The program uses
bilinear elements on a 6 x 6 grid, with one grid line on the fuel/reflector boundary.

Where the material changes, the slope of the flux jumps: the exact flux is not smooth there. The
checker covers this case: it proves, with exact fractions, a bound on the energy of the error
for every exact flux that is smooth inside each cell and has the same value and the same net
flow (D ∂u/∂x) on both sides of every cell edge. The source is chosen so that the exact flux is
known, so the script also prints the true error. All data are invented.

It also bounds one number an engineer wants: the average flux over the fuel region. An energy
bound says nothing about single points in 2D, but this average gets a guaranteed range, from
a second (dual) problem whose load is the averaging weight.

Model: -D (u_xx + u_yy) + Σa u = S(x, y), with D, Σa and S given per cell.

Usage:
    python3 plate_error_reflector.py            # build, check, print a summary
    python3 plate_error_reflector.py --write    # also refresh examples/certificates/

Topic: Nuclear and radiation
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, check, plate_error_certificate, plate_fem, plate_goal,
                         _p2_add, _p2_dx, _p2_dy, _p2_eval, _p2_intrect, _p2_outer, _p2_scale,
                         _cell_points)

D_FUEL, D_REFL = F(12, 10), F(9, 10)            # diffusion coefficients, cm
SA_FUEL, SA_REFL = F(3, 100), F(1, 100)         # absorption cross-sections, 1/cm
EDGE = 30                                       # fuel/reflector boundary, cm
WIDTH = 60                                      # the quarter is 0..60 by 0..60 cm
X = [F(10 * i) for i in range(7)]
Y = X
CUT = ["left", "bottom"]                        # the symmetry lines x = 0 and y = 0
C = 8                                           # scale: 1.04e8 n/cm²/s at the centre

# Exact flux u = C p(x) (60² − y²). In the fuel p = 3600 − x². In the reflector p is the
# quadratic with the same value and the same net flow D p' at x = 30, and p(60) = 0.
P_FUEL = [3600, 0, -1]
_slope = D_FUEL * (-2 * EDGE) / D_REFL          # p'(30) on the reflector side
_val = 3600 - EDGE ** 2
_curv = -(_val + _slope * (WIDTH - EDGE)) / (WIDTH - EDGE) ** 2
# p = _val + _slope (x − 30) + _curv (x − 30)², written in powers of x.
P_REFL = [_val - _slope * EDGE + _curv * EDGE ** 2, _slope - 2 * _curv * EDGE, _curv]
Y_PART = [WIDTH ** 2, 0, -1]


def fuel(i: int) -> bool:
    """Cell column i is fuel."""
    return X[i + 1] <= EDGE


def exact(i: int) -> list:
    """The exact flux on cell column i."""
    return _p2_scale(C, _p2_outer(P_FUEL if fuel(i) else P_REFL, Y_PART))


N, M = len(X) - 1, len(Y) - 1
A_CELLS = [[D_FUEL if fuel(i) else D_REFL] * M for i in range(N)]
C_CELLS = [[SA_FUEL if fuel(i) else SA_REFL] * M for i in range(N)]
# The source that gives this flux, cell by cell: S = −D Δu + Σa u.
F_CELLS = [[_p2_add(_p2_scale(-A_CELLS[i][0], _p2_add(_p2_dx(_p2_dx(exact(i))),
                                                       _p2_dy(_p2_dy(exact(i))))),
                    _p2_scale(C_CELLS[i][0], exact(i)))] * M for i in range(N)]

U = plate_fem(a=1, f=[], x=X, y=Y, insulated=CUT, a_cells=A_CELLS, c_cells=C_CELLS,
              f_cells=F_CELLS)
GOOD = {"plate_error_reflector": plate_error_certificate(
    a=1, f=[], x=X, y=Y, U=U, insulated=CUT, a_cells=A_CELLS, c_cells=C_CELLS,
    f_cells=F_CELLS)}
# The average flux over the fuel: weight 1 / (fuel area) on the fuel cells, 0 elsewhere.
FUEL_AREA = EDGE * WIDTH
WEIGHT = [[[[F(1, FUEL_AREA)]] if fuel(i) else [] for _ in range(M)] for i in range(N)]
GOOD["plate_error_reflector_average"] = plate_goal(GOOD["plate_error_reflector"], WEIGHT)
TRUE_AVERAGE = sum(_p2_intrect(exact(i), X[i], X[i + 1], Y[j], Y[j + 1])
                   for i in range(N) if fuel(i) for j in range(M)) / FUEL_AREA

# The reflector given the fuel's absorption: the flux no longer balances the source. Refused.
_bad = dict(GOOD["plate_error_reflector"])
_bad["cCells"] = [[{"num": 3, "den": 100}] * M for _ in range(N)]
# Claiming a range ten times narrower than the proof gives: refused.
_narrow = json.loads(json.dumps(GOOD["plate_error_reflector_average"]))
_g = _narrow["goal"]
_lo, _hi = F(_g["lo"]["num"], _g["lo"]["den"]), F(_g["hi"]["num"], _g["hi"]["den"])
_mid, _half = (_lo + _hi) / 2, (_hi - _lo) / 20
_g["lo"] = {"num": (_mid - _half).numerator, "den": (_mid - _half).denominator}
_g["hi"] = {"num": (_mid + _half).numerator, "den": (_mid + _half).denominator}
BAD = {"plate_error_reflector_wrong_absorption": _bad,
       "plate_error_reflector_average_narrow": _narrow}


def true_error() -> float:
    """sqrt(Σ ∫ D |∇u − ∇u_h|² + Σa (u − u_h)²) with the known flux (Gauss points)."""
    tot = 0.0
    for i in range(N):
        uf = [[float(t) for t in r] for r in exact(i)]
        uxf = [[float(t) for t in r] for r in _p2_dx(exact(i))]
        uyf = [[float(t) for t in r] for r in _p2_dy(exact(i))]
        d, s_a = float(A_CELLS[i][0]), float(C_CELLS[i][0])
        for j in range(M):
            x0, x1, y0, y1 = (float(v) for v in (X[i], X[i + 1], Y[j], Y[j + 1]))
            a, b, c, e = U[i][j], U[i + 1][j], U[i][j + 1], U[i + 1][j + 1]
            for px, py, w in _cell_points(x0, x1, y0, y1):
                s, t = (px - x0) / (x1 - x0), (py - y0) / (y1 - y0)
                uh = a * (1 - s) * (1 - t) + b * s * (1 - t) + c * (1 - s) * t + e * s * t
                uhx = ((b - a) * (1 - t) + (e - c) * t) / (x1 - x0)
                uhy = ((c - a) * (1 - s) + (e - b) * s) / (y1 - y0)
                tot += w * (d * ((_p2_eval(uxf, px, py) - uhx) ** 2 +
                                 (_p2_eval(uyf, px, py) - uhy) ** 2) +
                            s_a * (_p2_eval(uf, px, py) - uh) ** 2)
    return tot ** 0.5


def main() -> int:
    t = GOOD["plate_error_reflector"]["tol"]
    tol = t["num"] / t["den"]
    exact_centre = float(C * 3600 * 3600)
    print(f"flux at the centre (finite elements): {U[0][0]:.4e} n/cm²/s "
          f"(exact {exact_centre:.4e})")
    print(f"proved bound on the error, energy norm: {tol:.4e}")
    print(f"true error (known exact flux):          {true_error():.4e}")
    g = GOOD["plate_error_reflector_average"]["goal"]
    lo, hi = g["lo"]["num"] / g["lo"]["den"], g["hi"]["num"] / g["hi"]["den"]
    print(f"average flux in the fuel, proved range: [{lo:.5e}, {hi:.5e}]")
    print(f"average flux in the fuel, exact:         {float(TRUE_AVERAGE):.5e}\n")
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
