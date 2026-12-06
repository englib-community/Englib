#!/usr/bin/env python3
"""Is this mesh fine enough? A proved bound on the error of a finite element torsion model.

A steel bar with an angle (L-shaped) cross-section is twisted. Each leg is 60 mm long and 20 mm
thick. Prandtl's stress function φ describes the shear stresses in the section: they are its
slopes. It solves −Δφ = 2 (for a unit rate of twist times the shear modulus), with φ = 0 on the
outline. The torsion constant is J = ∫ |∇φ|² (mm⁴).

Linear finite elements on triangles give φ on two meshes:
* coarse: squares of 5 mm, each cut into two triangles (160 triangles);
* fine: squares of 2.5 mm (640 triangles).

Results (the error is measured in energy, ∫ |∇φ − ∇φ_h|², and shown as a percentage of the same
measure of the computed φ_h, whose square is the computed torsion constant):
* proved: coarse mesh, error at most about 43 %; fine mesh, at most about 23 %. This holds for
  the true φ, whatever it is, although its slope (the stress) grows without limit at the sharp
  inner corner.
* refused: a claim that the coarse mesh is good to 20 %.

A real angle has a rounded inner corner (a fillet), and the peak stress there is not bounded by
this check: the bound is on the energy of the error, not on the stress at a point. This says
nothing about a real bar or its safety.

Usage:
    python3 tri_angle_torsion.py            # build, check, print a summary
    python3 tri_angle_torsion.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import math
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, tri_error_certificate, tri_fem, tri_grid
from englib_cert.tri import tri_energy

LEG = 60          # mm, length of each leg
THICK = 20        # mm, thickness of each leg
MESHES = {"coarse": F(5), "fine": F(5, 2)}    # mm, size of the squares


def model(h):
    """The mesh and the boundary of the angle section, with squares of size ``h``."""
    lines = [h * i for i in range(int(LEG / h) + 1)]
    nodes, triangles, outline = tri_grid(lines, lines,
                                         lambda i, j: lines[i] < THICK or lines[j] < THICK)
    return dict(nodes=nodes, triangles=triangles, a=1, f=2, fixed=outline)


def frac(r: dict) -> F:
    """A fraction from the certificate's {num, den}."""
    return F(r["num"], r["den"])


def rat(v: F) -> dict:
    """A fraction as {num, den}."""
    return {"num": v.numerator, "den": v.denominator}


GOOD = {}
SIZE = {}
for _name, _h in MESHES.items():
    _m = model(_h)
    GOOD[f"tri_angle_torsion_{_name}"] = tri_error_certificate(U=tri_fem(**_m), **_m)
    SIZE[_name] = math.sqrt(tri_energy(GOOD[f"tri_angle_torsion_{_name}"]))
# Claim: the coarse mesh is good to 20 % (of the size of its computed φ). Refused.
_claim = json.loads(json.dumps(GOOD["tri_angle_torsion_coarse"]))
_claim["tol"] = rat(F(SIZE["coarse"] * 0.20).limit_denominator(10 ** 9))
BAD = {"tri_angle_torsion_coarse_twenty_percent": _claim}


def main() -> int:
    for name in MESHES:
        tol = float(frac(GOOD[f"tri_angle_torsion_{name}"]["tol"]))
        print(f"{name:6s} mesh: {len(GOOD[f'tri_angle_torsion_{name}']['triangles'])} triangles, "
              f"computed J = {SIZE[name] ** 2:9.0f} mm⁴, proved error at most {tol:6.1f} "
              f"({100 * tol / SIZE[name]:4.1f} % of {SIZE[name]:.1f})")
    print()
    results = check(list(GOOD.values()) + list(BAD.values()))
    names = list(GOOD) + [f"(should fail) {k}" for k in BAD]
    ok_all = True
    for name, res in zip(names, results):
        print(f"{name:55s} {res.verdict if res.ok else 'REFUSED: ' + str(res.error)}")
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
