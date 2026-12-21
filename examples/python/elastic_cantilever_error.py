#!/usr/bin/env python3
"""How wrong is a finite element model of a plate? A proved bound on the error of its displacement.

A steel plate 400 mm long and 100 mm deep, held along its left end, with a pressure of 1 MPa on
its top edge (plane stress, per mm of thickness; E = 210 GPa, ν = 0.3; the rest of the outline
free). Linear triangles on squares of 50 mm (32 triangles), as a quick model would use.

The error of the finite element displacement is measured in energy,
‖u − u_h‖² = ∫ ε(u − u_h) · C ε(u − u_h). The certificate gives a balanced stress (from an Airy
stress function), and the Lean checker proves the bound for every true displacement, whatever it
is (the constitutive relation error).

Results:
* proved: ‖u − u_h‖ is at most about 3.8 (in √(N·mm) per mm of thickness), while ‖u_h‖ is
  about 4.3: linear triangles two deep are much too stiff in bending, and the coarse model is far
  from converged;
* refused: a bound of half that.

This says nothing about a real plate, its strength or its safety.

Usage:
    python3 elastic_cantilever_error.py            # build, check, print a summary
    python3 elastic_cantilever_error.py --write    # also refresh examples/certificates/

Topic: How wrong can a computer model be?
"""

from __future__ import annotations

import json
import math
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, check, elastic_fem, elastic_plane_stress,
                         elastic_tri_error_certificate, tri_grid)

LENGTH, DEPTH = 400, 100          # mm
H = 50                            # mm, size of the squares
E, NU = 210000, F(3, 10)          # MPa, Poisson's ratio
PRESSURE = 1                      # MPa on the top edge


def model():
    """The mesh, the material and the sides on the edge."""
    xs = [F(H * i) for i in range(LENGTH // H + 1)]
    ys = [F(H * j) for j in range(DEPTH // H + 1)]
    nodes, triangles, outline = tri_grid(xs, ys)
    edges = {}
    for k, i in outline:
        (x0, y0), (x1, y1) = nodes[triangles[k][i]], nodes[triangles[k][(i + 1) % 3]]
        if x0 == x1 == 0:
            edges[(k, i)] = {"fix": "xy"}
        elif y0 == y1 == DEPTH:
            edges[(k, i)] = {"pressure": PRESSURE}
    return dict(nodes=nodes, triangles=triangles, C=elastic_plane_stress(E, NU), edges=edges)


def frac(r: dict) -> F:
    """A fraction from the certificate's {num, den}."""
    return F(r["num"], r["den"])


def energy(m, U) -> float:
    """∫ ε(u_h) · C ε(u_h), in floats."""
    C = [[float(v) for v in row] for row in m["C"]]
    total = 0.0
    for t in m["triangles"]:
        (x0, y0), (x1, y1), (x2, y2) = (tuple(map(float, m["nodes"][v])) for v in t)
        J = (x1 - x0) * (y2 - y0) - (x2 - x0) * (y1 - y0)
        dN = [((y1 - y2) / J, (x2 - x1) / J), ((y2 - y0) / J, (x0 - x2) / J),
              ((y0 - y1) / J, (x1 - x0) / J)]
        e = [sum(dN[a][0] * U[t[a]][0] for a in range(3)),
             sum(dN[a][1] * U[t[a]][1] for a in range(3)),
             sum(dN[a][1] * U[t[a]][0] + dN[a][0] * U[t[a]][1] for a in range(3))]
        total += J / 2 * sum(e[r] * C[r][c] * e[c] for r in range(3) for c in range(3))
    return total


_m = model()
_U = elastic_fem(**_m)
SIZE = math.sqrt(energy(_m, _U))
GOOD = {"elastic_cantilever": elastic_tri_error_certificate(U=_U, **_m)}
_tight = json.loads(json.dumps(GOOD["elastic_cantilever"]))
_t = frac(_tight["tol"]) / 2
_tight["tol"] = {"num": _t.numerator, "den": _t.denominator}
BAD = {"elastic_cantilever_half": _tight}


def main() -> int:
    c = GOOD["elastic_cantilever"]
    tol = float(frac(c["tol"]))
    tip = max(range(len(_U)), key=lambda v: (_m["nodes"][v][0], -_m["nodes"][v][1]))
    print(f"{len(c['triangles'])} triangles, deflection at the tip {_U[tip][1]:.4f} mm")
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
