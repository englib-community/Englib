#!/usr/bin/env python3
"""Is this 3D mesh fine enough? A proved bound on the error of a finite element neutron flux.

A cube of fuel, 60 x 60 x 60 cm, holds a fixed neutron source. It is wrapped in a reflector,
10 cm thick on every side. Outside, the flux is taken as 0. One-group diffusion:
−D Δφ + Σa φ = S, with D, Σa and S different in fuel and reflector (no source in the
reflector).

By symmetry only one eighth is modelled: 0..40 cm along each axis, with the fuel in 0..30 cm.
The three symmetry planes are insulated (nothing flows across them). Trilinear finite elements
give the flux on two meshes:
* coarse: bricks of 10 cm everywhere (64 bricks);
* refined: the reflector split at 32.5 and 35 cm, where the flux drops off fast (216 bricks).

Results (the error is measured in energy, Σ ∫ (D |∇φ − ∇φ_h|² + Σa (φ − φ_h)²), and shown as
a percentage of the same measure of the computed flux):
* proved: coarse mesh, error at most about 37 %; refined mesh, at most about 10 %. This holds
  for the true solution, whatever it is, although its slope jumps where fuel meets reflector
  and it is not smooth along edges and at corners.
* refused: a claim that the coarse mesh is good to 10 %.

All data are invented. One group and a flux of 0 at the outer surface are simplifications:
this says nothing about a real reactor or its safety.

Usage:
    python3 brick_source_block.py            # build, check, print a summary
    python3 brick_source_block.py --write    # also refresh examples/certificates/

Topic: Nuclear and radiation
"""

from __future__ import annotations

import json
import math
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, brick_error_certificate, brick_fem, check
from englib_cert.brick import brick_energy

FUEL = {"D": F(12, 10), "absorption": F(3, 100), "source": 1}     # cm, 1/cm, n/cm³/s
REFLECTOR = {"D": F(16, 100), "absorption": F(2, 100), "source": 0}
MESHES = {"coarse": [0, 10, 20, 30, 40],          # cm, along each axis; fuel up to 30 cm
          "refined": [0, 10, 20, 30, F(65, 2), 35, 40]}
SYMMETRY = ["xMin", "yMin", "zMin"]             # the planes x = 0, y = 0, z = 0


def args(planes):
    """The model on a mesh with these grid planes along each axis."""
    n = len(planes) - 1

    def per_brick(key):
        return [[[(FUEL if max(planes[i], planes[j], planes[k]) < 30 else REFLECTOR)[key]
                  for k in range(n)] for j in range(n)] for i in range(n)]
    return dict(a=1, f=0, x=planes, y=planes, z=planes, insulated=SYMMETRY,
                a_cells=per_brick("D"), c_cells=per_brick("absorption"),
                f_cells=per_brick("source"))


def frac(r: dict) -> F:
    """A fraction from the certificate's {num, den}."""
    return F(r["num"], r["den"])


def rat(v: F) -> dict:
    """A fraction as {num, den}."""
    return {"num": v.numerator, "den": v.denominator}


GOOD = {}
SIZE = {}
for _name, _planes in MESHES.items():
    _a = args(_planes)
    GOOD[f"brick_source_block_{_name}"] = brick_error_certificate(U=brick_fem(**_a), **_a)
    SIZE[_name] = math.sqrt(brick_energy(GOOD[f"brick_source_block_{_name}"]))
# Claim: the coarse mesh is good to 10 % (of the size of its computed flux). Refused.
_claim = json.loads(json.dumps(GOOD["brick_source_block_coarse"]))
_claim["tol"] = rat(F(SIZE["coarse"] * 0.10).limit_denominator(10 ** 9))
BAD = {"brick_source_block_coarse_ten_percent": _claim}


def main() -> int:
    for name in MESHES:
        tol = float(frac(GOOD[f"brick_source_block_{name}"]["tol"]))
        print(f"{name:8s} mesh: proved error at most {tol:7.2f}, "
              f"{100 * tol / SIZE[name]:4.1f} % of the computed flux ({SIZE[name]:.2f})")
    print()
    results = check(list(GOOD.values()) + list(BAD.values()))
    names = list(GOOD) + [f"(should fail) {k}" for k in BAD]
    ok_all = True
    for name, res in zip(names, results):
        print(f"{name:50s} {res.verdict if res.ok else 'REFUSED: ' + str(res.error)}")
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
