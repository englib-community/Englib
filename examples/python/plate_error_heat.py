#!/usr/bin/env python3
"""How wrong can a finite element solution be? Steady heat in a steel plate 0.4 m by 0.3 m,
with its edges held at the reference temperature. The heat source is strongest in the middle and
zero at the corners. (The theorem needs a smooth exact solution, and with `u = 0` on the edges
that requires the source to be zero at the corners: a uniform source does not qualify.) The
program uses bilinear elements on an 8 x 6 grid. The checker proves, with exact fractions, a
bound on the energy of the error that holds for every smooth exact solution. Here the exact
solution is known, so the script also prints the true error. All data are invented.

Usage:
    python3 plate_error_heat.py            # build, check, print a summary
    python3 plate_error_heat.py --write    # also refresh examples/certificates/

Topic: How wrong can a computer model be?
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import fraction_text, read_fraction, ENGLIB_HOME, check, plate_error_certificate, plate_fem

A = 50                    # conductivity of steel, W/(m K)
LX, LY = F(4, 10), F(3, 10)               # plate size, m
C = 32_000                # the exact solution is u = C x (LX - x) y (LY - y), in K
X = [LX * i / 8 for i in range(9)]        # 8 cells
Y = [LY * j / 6 for j in range(7)]        # 6 cells
# Heat source f = -A Δu = 2 A C (x (LX - x) + y (LY - y)), W/m^3: 200 kW/m^3 in the middle,
# 0 at the corners. Row k holds the coefficients of x^k y^0, x^k y^1, ...
K2 = 2 * A * C
LOAD = [[0, K2 * LY, -K2], [K2 * LX], [-K2]]

U = plate_fem(a=A, f=LOAD, x=X, y=Y)

# Second case: the left edge rests against insulation (no heat crosses it) and the other edges
# are held at 20 °C. Exact solution: u = 20 + C (LX² − x²) y (LY − y), in °C.
LOAD2 = [[K2 * LX * LX, K2 * LY, -K2], [], [-K2]]   # 2 A C (y (LY − y) + LX² − x²)
U2 = plate_fem(a=A, f=LOAD2, x=X, y=Y, g=[[20]], insulated=["left"])

GOOD = {"plate_error_heat": plate_error_certificate(a=A, f=LOAD, x=X, y=Y, U=U),
        "plate_error_heat_insulated": plate_error_certificate(
            a=A, f=LOAD2, x=X, y=Y, U=U2, g=[[20]], insulated=["left"])}
# A claim ten times too small is refused.
_bad = plate_error_certificate(a=A, f=LOAD, x=X, y=Y, U=U)
_bad["tol"] = fraction_text(read_fraction(_bad["tol"]) / 10)
# Claiming that the right edge is insulated too: heat does flow across it, so this is refused.
_bad2 = dict(GOOD["plate_error_heat_insulated"], insulated=["left", "right"])
BAD = {"plate_error_heat_too_small": _bad, "plate_error_heat_wrong_edge": _bad2}


def energy_norm() -> float:
    """sqrt(Σ ∫ a |∇u_h|²): the size of the solution itself, to compare the bound with."""
    tot = 0.0
    for i in range(len(X) - 1):
        for j in range(len(Y) - 1):
            hx, hy = float(X[i + 1] - X[i]), float(Y[j + 1] - Y[j])
            a, b, c, d = U[i][j], U[i + 1][j], U[i][j + 1], U[i + 1][j + 1]
            # exact integral of |∇u_h|² for a bilinear function on a cell
            gx = [(b - a) / hx, (d - c) / hx]
            gy = [(c - a) / hy, (d - b) / hy]
            ix = (gx[0] ** 2 + gx[0] * gx[1] + gx[1] ** 2) / 3
            iy = (gy[0] ** 2 + gy[0] * gy[1] + gy[1] ** 2) / 3
            tot += A * (ix + iy) * hx * hy
    return tot ** 0.5


def true_error() -> float:
    """sqrt(Σ ∫ a |∇u − ∇u_h|²) with the known exact solution (Gauss points, 4 x 4 per cell)."""
    g = [(-0.8611363115940526, 0.3478548451374538), (-0.3399810435848563, 0.6521451548625461),
         (0.3399810435848563, 0.6521451548625461), (0.8611363115940526, 0.3478548451374538)]
    lx, ly = float(LX), float(LY)
    tot = 0.0
    for i in range(len(X) - 1):
        for j in range(len(Y) - 1):
            x0, y0 = float(X[i]), float(Y[j])
            hx, hy = float(X[i + 1]) - x0, float(Y[j + 1]) - y0
            a, b, c, d = U[i][j], U[i + 1][j], U[i][j + 1], U[i + 1][j + 1]
            for s, ws in g:
                for t, wt in g:
                    p, q = (s + 1) / 2, (t + 1) / 2
                    x, y = x0 + p * hx, y0 + q * hy
                    uhx = ((b - a) * (1 - q) + (d - c) * q) / hx
                    uhy = ((c - a) * (1 - p) + (d - b) * p) / hy
                    ux = C * (lx - 2 * x) * y * (ly - y)
                    uy = C * x * (lx - x) * (ly - 2 * y)
                    tot += ws * wt * hx * hy / 4 * A * ((ux - uhx) ** 2 + (uy - uhy) ** 2)
    return tot ** 0.5


def main() -> int:
    t = GOOD["plate_error_heat"]["tol"]
    tol = float(read_fraction(t))
    print(f"hottest point (finite elements): {max(max(r) for r in U):.3f} K above the edges")
    print(f"proved bound on the error, energy norm: {tol:.4f} "
          f"({100 * tol / energy_norm():.1f} % of the solution's own energy norm)")
    print(f"true error (known exact solution):       {true_error():.4f}\n")
    results = check(list(GOOD.values()) + list(BAD.values()))
    names = list(GOOD) + [f"(should fail) {k}" for k in BAD]
    ok_all = True
    for name, res in zip(names, results):
        print(f"{name:40s} {res.verdict if res.ok else 'REFUSED: ' + str(res.error)}")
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
