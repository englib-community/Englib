#!/usr/bin/env python3
"""How good is the stress error estimate of a finite element program? A proved range for it.

A steel plate 400 mm long and 100 mm deep, held along its left end, with a pressure of 1 MPa on
its top edge (plane stress, per mm of thickness; E = 210 GPa, ν = 0.3). Linear triangles on
squares of 50 mm and of 25 mm. All data are invented.

Structural programs report a Zienkiewicz–Zhu error estimate: they smooth the stress across the
elements ("recovered" stress σ*) and measure its distance to the finite element stress. That is
an estimate, not a bound. The certificate proves the true error in energy lies between a lower
bound (from a test displacement made of bubbles) and an upper bound (from a balanced stress),
so the effectivity index of the estimate, η* / ‖u − u_h‖, lies in a proved range.

Results:
- accepted, for each mesh: the error between two proved bounds, and the effectivity index of
  the patch-recovery estimate in a proved range;
- refused: a claimed effectivity range of [0.95, 1.05], narrower than what is proved.

This says nothing about a real plate, its strength or its safety.

Usage:
    python3 elastic_zz_effectivity.py            # build, check, print a summary
    python3 elastic_zz_effectivity.py --write    # also refresh examples/certificates/

Question: Is the error estimate of my finite element program reliable?
Topic: How wrong can a computer model be?
"""

from __future__ import annotations

import copy
import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, check, elastic_fem, elastic_plane_stress,
                         elastic_tri_error_certificate, elastic_tri_lower, elastic_tri_recovered,
                         read_fraction, tri_grid)

LENGTH, DEPTH = 400, 100          # mm
E, NU = 210000, F(3, 10)          # MPa, Poisson's ratio
PRESSURE = 1                      # MPa on the top edge
#: Sizes of the squares of the two meshes (mm).
SIZES = (50, 25)


def model(h):
    """The mesh of squares of size ``h``, the material and the sides on the edge."""
    xs = [F(h * i) for i in range(LENGTH // h + 1)]
    ys = [F(h * j) for j in range(DEPTH // h + 1)]
    nodes, triangles, outline = tri_grid(xs, ys)
    edges = {}
    for k, i in outline:
        (x0, y0), (x1, y1) = nodes[triangles[k][i]], nodes[triangles[k][(i + 1) % 3]]
        if x0 == x1 == 0:
            edges[(k, i)] = {"fix": "xy"}
        elif y0 == y1 == DEPTH:
            edges[(k, i)] = {"pressure": PRESSURE}
    return dict(nodes=nodes, triangles=triangles, C=elastic_plane_stress(E, NU), edges=edges)


def certificate(h):
    m = model(h)
    c = elastic_tri_error_certificate(**m, U=elastic_fem(**m))
    return elastic_tri_recovered(elastic_tri_lower(c), method="spr")


GOOD = {f"elastic_zz_plate_{h}mm": certificate(h) for h in SIZES}
BAD = {"elastic_zz_plate_narrow": copy.deepcopy(GOOD[f"elastic_zz_plate_{SIZES[0]}mm"])}
BAD["elastic_zz_plate_narrow"]["recovered"]["effectivity"] = ["19/20", "21/20"]


def main() -> int:
    for name, c in GOOD.items():
        lo, tol = float(read_fraction(c["lower"]["lo"])), float(read_fraction(c["tol"]))
        t_lo, t_hi = (float(read_fraction(v)) for v in c["recovered"]["effectivity"])
        print(f"{name}: {len(c['triangles'])} triangles; error in energy between {lo:.4f} and "
              f"{tol:.4f}; ZZ effectivity index in [{t_lo:.3f}, {t_hi:.3f}]")
    ok_all = True
    results = check(list(GOOD.values()) + list(BAD.values()))
    names = list(GOOD) + [f"(should fail) {k}" for k in BAD]
    for name, res in zip(names, results):
        print(f"{name:40s} {res.verdict if res.ok else 'REFUSED: ' + str(res.error)[:110]}")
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
