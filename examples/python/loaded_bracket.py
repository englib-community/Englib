#!/usr/bin/env python3
"""How far does a loaded bracket bend? A proved range for a displacement and a stress, in 3D.

An L-shaped steel bracket is fixed to a wall by its upright leg, and carries a load on the free half
of its shelf.

* The bracket: 20 mm wide, the shelf reaches 40 mm from the wall, the upright leg is 40 mm high, and
  both legs are 10 mm thick. The back of the upright leg cannot move.
* The load: 2 kN down, spread evenly over the outer 20 mm of the top of the shelf.
* Steel: Young's modulus 210 000 MPa, Poisson's ratio 0.3.

By symmetry only half of the width is modelled: on the middle plane nothing moves sideways. Linear
finite elements on tetrahedra give the displacement. Two numbers are wanted: how far the loaded
surface goes down on average, and the average stress along the shelf in the lower half of its
thickness, over the 10 mm next to the upright leg.

Results:
* proved: for the true solution of the model, whatever it is, each number lies in a range the
  checker verifies. The range gets narrower as the mesh gets finer.
* refused: a claim that the coarse mesh gives the displacement to one per cent.

The model is a simplification (a perfectly rigid wall, no screws, no fillet in the corner, a linear
material). An average stress says nothing about the largest one, and none of this says that a real
bracket is safe.

Usage:
    python3 loaded_bracket.py            # build, check, print a summary
    python3 loaded_bracket.py --fine     # also with the finest mesh
    python3 loaded_bracket.py --write    # also refresh examples/certificates/

Topic: How wrong can a computer model be?
"""

from __future__ import annotations

import json
import os
import sys
from fractions import Fraction as F

os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")    # many threads make scipy's solver slow

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, check, elastic_isotropic, elastic_tet_error_certificate,
                         elastic_tet_fem, elastic_tet_goal, elastic_tet_spread, read_fraction,
                         tet_grid)

HALF = 10                       # mm, half of the width (x from the middle plane to the side)
LONG, HIGH = 40, 40             # mm, reach of the shelf (y) and height of the upright leg (z)
THICK = 10                      # mm, thickness of both legs
LOAD_FROM = 20                  # mm, the load is on the shelf from here outwards
LOAD = 2000                     # N, on the whole bracket
STEEL = elastic_isotropic(210_000, F(3, 10))    # MPa
MESHES = {"coarse": F(10), "medium": F(5)}      # mm, size of the cubes
FINE = {"fine": F(5, 2)}                        # mm, with --fine: a minute or more


def model(h):
    """Half of the bracket with cubes of size ``h``: the mesh and its named parts."""
    def lines(length):
        return [h * i for i in range(int(length / h) + 1)]
    xs, ys, zs = lines(HALF), lines(LONG), lines(HIGH)
    nodes, tets, surface = tet_grid(xs, ys, zs, lambda i, j, k: ys[j] < THICK or
                                    zs[k] >= HIGH - THICK)

    def where(test):
        return [(k, i) for k, i in surface
                if all(test(nodes[nd]) for j, nd in enumerate(tets[k]) if j != i)]
    faces = {"wall": where(lambda p: p[1] == 0), "middle": where(lambda p: p[0] == 0),
             "load": where(lambda p: p[2] == HIGH and p[1] >= LOAD_FROM)}
    low = [all(THICK <= nodes[nd][1] <= 2 * THICK and nodes[nd][2] <= HIGH - F(THICK, 2)
               for nd in t) for t in tets]
    return dict(nodes=nodes, tetrahedra=tets), faces, low


def certificates(h):
    """The certificates for cubes of size ``h``: the displacement, and the stress if the mesh cuts
    the shelf at half its thickness."""
    mesh, faces, low = model(h)
    problem = dict(mesh, C=STEEL,
                   fixed=[{"faces": faces["wall"], "parts": "xyz"},
                          {"faces": faces["middle"], "parts": "x"}],
                   forces=elastic_tet_spread(faces=faces["load"], total=(0, 0, F(-LOAD, 2)),
                                             **mesh))
    cert = elastic_tet_error_certificate(U=elastic_tet_fem(**problem), **problem)
    down = elastic_tet_goal(cert, face_weight=elastic_tet_spread(
        faces=faces["load"], total=(0, 0, -1), **mesh))
    if not any(low):
        return [down]
    volume = F(HALF * THICK * THICK, 2)
    stress = elastic_tet_goal(cert, stress_weight=[
        (0, 1 / volume, 0, 0, 0, 0) if inside else (0,) * 6 for inside in low])
    return [down, stress]


def main() -> int:
    ok = True
    out = {}
    for name, h in {**MESHES, **(FINE if "--fine" in sys.argv else {})}.items():
        out[name] = certificates(h)
        for cert, what, unit in zip(out[name], ("goes down by", "stress along the shelf"),
                                    ("mm", "MPa")):
            verdict = check([cert])[0]
            ok &= verdict.ok
            lo, hi = (float(read_fraction(cert["goal"][e])) for e in ("lo", "hi"))
            print(f"{name:7} {len(cert['tetrahedra']):6} tetrahedra: {what} "
                  f"[{lo:.4g}, {hi:.4g}] {unit}, {'proved' if verdict.ok else 'REFUSED'}")
            if not verdict.ok:
                print("   ", verdict.error)
    coarse = out["coarse"][0]
    lo, hi = (read_fraction(coarse["goal"][e]) for e in ("lo", "hi"))
    middle = (lo + hi) / 2
    narrow = dict(coarse, goal=dict(coarse["goal"], lo=str(middle * F(199, 200)),
                                    hi=str(middle * F(201, 200))))
    verdict = check([narrow])[0]
    ok &= not verdict.ok
    print(f"claimed to one per cent on the coarse mesh: "
          f"{'accepted (wrong!)' if verdict.ok else 'refused, as it should be'}")
    if "--write" in sys.argv:
        folder = ENGLIB_HOME / "examples" / "certificates"
        for name, cert in (("valid_elastic_tet_error_bracket", coarse),
                           ("invalid_elastic_tet_error_bracket_range", narrow)):
            (folder / f"{name}.json").write_text(
                json.dumps(cert) + "\n")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
