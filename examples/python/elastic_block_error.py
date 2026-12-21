#!/usr/bin/env python3
"""How wrong is a finite element model of a solid block? A proved bound on the error in 3D.

A steel bar 400 mm long with a square section of 100 mm, held at its left end, with a pressure
of 1 MPa on its top face (3D elasticity, E = 210 GPa, ν = 0.3; the other faces free). Trilinear
bricks of 50 mm (8 × 2 × 2 = 32 bricks), as a quick model would use.

The error of the finite element displacement is measured in energy,
‖u − u_h‖² = ∫ ε(u − u_h) · C ε(u − u_h). The certificate gives a balanced stress (from
Maxwell stress functions), and the Lean checker proves the bound for every true displacement,
whatever it is (the constitutive relation error).

Results:
* proved: ‖u − u_h‖ is at most about 22 (in √(N·mm)), while ‖u_h‖ is about 52: trilinear
  bricks two deep are too stiff in bending, and the coarse model is far from converged;
* refused: a bound of half that.

This says nothing about a real bar, its strength or its safety.

Usage:
    python3 elastic_block_error.py            # build, check, print a summary
    python3 elastic_block_error.py --write    # also refresh examples/certificates/

Topic: How wrong can a computer model be?
"""

from __future__ import annotations

import json
import math
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, check, elastic_brick_error_certificate,
                         elastic_brick_faces, elastic_brick_fem, elastic_isotropic)

LENGTH, SIDE = 400, 100           # mm
H = 50                            # mm, size of the bricks
E, NU = 210000, F(3, 10)          # MPa, Poisson's ratio
PRESSURE = 1                      # MPa on the top face


def model():
    """The grid, the material and the faces on the boundary."""
    x = [F(H * i) for i in range(LENGTH // H + 1)]
    y = [F(H * j) for j in range(SIDE // H + 1)]
    z = [F(H * k) for k in range(SIDE // H + 1)]
    faces = {}
    for n, face, (i, j, k) in elastic_brick_faces(x, y, z):
        if face == "xMin" and i == 0:
            faces[(n, face)] = {"fix": "xyz"}
        elif face == "zMax":
            faces[(n, face)] = {"t": (0, 0, -PRESSURE)}
    return dict(x=x, y=y, z=z, C=elastic_isotropic(E, NU), faces=faces)


def energy(m, U) -> float:
    """∫ ε(u_h) · C ε(u_h), in floats: for the finite element solution it equals the work of the
    load, the pressure times the mean of the downward displacement on each loaded face."""
    total = 0.0
    nz = len(m["z"]) - 1
    for i in range(len(m["x"]) - 1):
        for j in range(len(m["y"]) - 1):
            area = float((m["x"][i + 1] - m["x"][i]) * (m["y"][j + 1] - m["y"][j]))
            mean = sum(U[(i + a, j + b, nz)][2] for a in (0, 1) for b in (0, 1)) / 4
            total += -PRESSURE * mean * area
    return total


def frac(r: dict) -> F:
    """A fraction from the certificate's {num, den}."""
    return F(r["num"], r["den"])


_m = model()
_U = elastic_brick_fem(**_m)
SIZE = math.sqrt(energy(_m, _U))
GOOD = {"elastic_block": elastic_brick_error_certificate(U=_U, **_m)}
_tight = json.loads(json.dumps(GOOD["elastic_block"]))
_t = frac(_tight["tol"]) / 2
_tight["tol"] = {"num": _t.numerator, "den": _t.denominator}
BAD = {"elastic_block_half": _tight}


def main() -> int:
    c = GOOD["elastic_block"]
    tol = float(frac(c["tol"]))
    tip = _U[(len(_m["x"]) - 1, 0, len(_m["z"]) - 1)]
    print(f"{len(c['bricks'])} bricks, deflection at the tip {tip[2]:.5f} mm")
    print(f"proved: ‖u − u_h‖ ≤ {tol:.3f}, with ‖u_h‖ = {SIZE:.3f}")
    print()
    results = check(list(GOOD.values()) + list(BAD.values()))
    names = list(GOOD) + [f"(should fail) {k}" for k in BAD]
    ok_all = True
    for name, res in zip(names, results):
        print(f"{name:40s} {res.verdict if res.ok else 'REFUSED: ' + str(res.error)}")
        ok_all &= res.ok != name.startswith("(should fail)")
    if "--write" in sys.argv:
        out = ENGLIB_HOME / "examples" / "certificates"
        for prefix, certs in (("valid", GOOD), ("invalid", BAD)):
            for name, cert in certs.items():
                (out / f"{prefix}_{name}.json").write_text(json.dumps(cert) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
