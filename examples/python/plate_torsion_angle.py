#!/usr/bin/env python3
"""The torsion constant J of a steel angle, 100 x 100 x 10 mm, with a guaranteed range.

When a bar is twisted, its stiffness is G J (G: shear modulus). For an L-shaped section, J has no
exact formula. The usual thin-wall estimate is J ≈ (b1 + b2 − t) t³ / 3 = 63,333 mm⁴.

Saint-Venant torsion (Prandtl's stress function φ): −Δφ = 2 in the section, φ = 0 on its
outline, and J = 2 ∫ φ dA. The angle is a plate made of grid cells (an L shape), so the
`plate-error` certificate applies, with the goal weight 2 on every cell. The grid is finer
across the thickness than along the legs.

At the sharp inner corner of the L, the slope of φ (the shear stress) grows without limit, like
r^(−1/3). The proof covers this. A real rolled angle has a root fillet there, which this model
leaves out (it makes J a little larger).

Results:
* proved: J lies in the range printed below;
* refused: a claim that J is near the thin-wall value. The proof shows J is lower, so the simple
  formula overestimates the stiffness of this angle.

What this does not say: anything about the strength of the angle, warping torsion, or a real
angle's fillets and tolerances.

Usage:
    python3 plate_torsion_angle.py            # build, check, print a summary
    python3 plate_torsion_angle.py --write    # also refresh examples/certificates/

Question: What is the torsion constant of a steel angle, within a guaranteed range?
Topic: Beams, columns, frames and trusses
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, plate_error_certificate, plate_fem, plate_goal

T = F(10)                                       # thickness, mm
B = F(100)                                      # leg length, mm
ACROSS = 5                                      # cells across the thickness
ALONG = 12                                      # cells along the rest of each leg
# Grid lines: fine across the thickness, coarser along the legs. The same in x and y.
X = [T * k / ACROSS for k in range(ACROSS)] + [T + (B - T) * k / ALONG for k in range(ALONG + 1)]
Y = X
N = M = len(X) - 1
# The L: cells in the vertical leg (i < ACROSS) or in the horizontal leg (j < ACROSS).
CELLS = [[i < ACROSS or j < ACROSS for j in range(M)] for i in range(N)]
LOAD = [[2]]                                    # −Δφ = 2 (twist per length times G set to 1)
THIN_WALL = (2 * B - T) * T ** 3 / 3            # 63,333 mm⁴

U = plate_fem(a=1, f=LOAD, x=X, y=Y, cells=CELLS)
_energy = plate_error_certificate(a=1, f=LOAD, x=X, y=Y, U=U, cells=CELLS)
# J = Σ ∫ 2 φ over the cells of the angle.
WEIGHT = [[[[2]] if CELLS[i][j] else [] for j in range(M)] for i in range(N)]
GOOD = {"plate_torsion_angle": plate_goal(_energy, WEIGHT)}


def frac(r: dict) -> F:
    """A fraction from the certificate's {num, den}."""
    return F(r["num"], r["den"])


def rat(v: F) -> dict:
    """A fraction as {num, den}."""
    return {"num": v.numerator, "den": v.denominator}


# Claim that J is within 1 % of the thin-wall value: refused.
_thin = json.loads(json.dumps(GOOD["plate_torsion_angle"]))
_thin["goal"]["lo"] = rat(THIN_WALL * F(99, 100))
_thin["goal"]["hi"] = rat(THIN_WALL * F(101, 100))
BAD = {"plate_torsion_angle_thin_wall": _thin}


def main() -> int:
    g = GOOD["plate_torsion_angle"]["goal"]
    lo, hi = float(frac(g["lo"])), float(frac(g["hi"]))
    cells = sum(map(sum, CELLS))
    print(f"angle {B} x {B} x {T} mm, {cells} cells")
    print(f"torsion constant J, proved range: [{lo:,.0f}, {hi:,.0f}] mm⁴")
    print(f"thin-wall estimate:               {float(THIN_WALL):,.0f} mm⁴ "
          f"({float(THIN_WALL) / hi - 1:+.1%} above the proved maximum)\n")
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
                (out / f"{prefix}_{name}.json").write_text(json.dumps(c) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
