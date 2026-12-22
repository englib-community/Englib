#!/usr/bin/env python3
"""How wrong can a finite element neutron flux be? One-group diffusion with a fixed source in a
square block of a subcritical assembly, 100 cm wide. By symmetry only a quarter is modelled:
the two cut edges have no net flow across them ("insulated"), and the flux is 0 on the outer
edges. The program uses bilinear elements on a 6 x 6 grid. The checker proves, with exact
fractions, a bound on the energy of the error that holds for every smooth exact solution. The
source is chosen so that the exact flux is known, so the script also prints the true error.
All data are invented.

Model: -D (u_xx + u_yy) + Σa u = S(x, y), with u the flux (n/cm²/s).

Usage:
    python3 plate_error_diffusion.py            # build, check, print a summary
    python3 plate_error_diffusion.py --write    # also refresh examples/certificates/

Topic: Nuclear and radiation
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (read_fraction, ENGLIB_HOME, check, plate_error_certificate, plate_fem, _p2_add,
                         _p2_dx, _p2_dy, _p2_eval, _p2_outer, _p2_scale, _cell_points)

D = F(12, 10)             # diffusion coefficient, cm
SIGMA_A = F(3, 100)       # absorption cross-section, 1/cm
HALF = 50                 # half-width of the block, cm (the quarter is 0..50 by 0..50)
C = 16                    # exact flux u = C (50² − x²)(50² − y²): 1e8 n/cm²/s at the centre
X = [F(HALF * i, 6) for i in range(7)]
Y = X
CUT = ["left", "bottom"]  # the symmetry lines x = 0 and y = 0

U_EXACT = _p2_scale(C, _p2_outer([HALF ** 2, 0, -1], [HALF ** 2, 0, -1]))
# The source that gives this flux: S = −D Δu + Σa u.
SOURCE = _p2_add(_p2_scale(-D, _p2_add(_p2_dx(_p2_dx(U_EXACT)), _p2_dy(_p2_dy(U_EXACT)))),
                 _p2_scale(SIGMA_A, U_EXACT))

U = plate_fem(a=D, f=SOURCE, x=X, y=Y, insulated=CUT, c=SIGMA_A)
GOOD = {"plate_error_diffusion": plate_error_certificate(
    a=D, f=SOURCE, x=X, y=Y, U=U, insulated=CUT, c=SIGMA_A)}
# Leaving out the absorption term: the flux no longer balances the source. Refused.
_bad = dict(GOOD["plate_error_diffusion"])
del _bad["c"]
BAD = {"plate_error_diffusion_no_absorption": _bad}


def true_error() -> float:
    """sqrt(Σ ∫ D |∇u − ∇u_h|² + Σa (u − u_h)²) with the known flux (Gauss points)."""
    uf = [[float(t) for t in r] for r in U_EXACT]
    uxf = [[float(t) for t in r] for r in _p2_dx(U_EXACT)]
    uyf = [[float(t) for t in r] for r in _p2_dy(U_EXACT)]
    tot = 0.0
    for i in range(len(X) - 1):
        for j in range(len(Y) - 1):
            x0, x1, y0, y1 = (float(v) for v in (X[i], X[i + 1], Y[j], Y[j + 1]))
            a, b, c, d = U[i][j], U[i + 1][j], U[i][j + 1], U[i + 1][j + 1]
            for px, py, w in _cell_points(x0, x1, y0, y1):
                s, t = (px - x0) / (x1 - x0), (py - y0) / (y1 - y0)
                uh = a * (1 - s) * (1 - t) + b * s * (1 - t) + c * (1 - s) * t + d * s * t
                uhx = ((b - a) * (1 - t) + (d - c) * t) / (x1 - x0)
                uhy = ((c - a) * (1 - s) + (d - b) * s) / (y1 - y0)
                tot += w * (float(D) * ((_p2_eval(uxf, px, py) - uhx) ** 2 +
                                        (_p2_eval(uyf, px, py) - uhy) ** 2) +
                            float(SIGMA_A) * (_p2_eval(uf, px, py) - uh) ** 2)
    return tot ** 0.5


def main() -> int:
    t = GOOD["plate_error_diffusion"]["tol"]
    tol = float(read_fraction(t))
    print(f"flux at the centre (finite elements): {U[0][0]:.4e} n/cm²/s (exact 1.0000e+08)")
    print(f"proved bound on the error, energy norm: {tol:.4e}")
    print(f"true error (known exact flux):          {true_error():.4e}\n")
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
