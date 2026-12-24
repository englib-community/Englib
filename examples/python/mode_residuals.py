#!/usr/bin/env python3
"""Natural frequencies of a cantilever steel plate, enclosed from computed modes. All data are
invented.

A steel plate, 200 mm × 50 mm × 10 mm, is clamped along one short edge and vibrates in its
plane (plane stress, linear triangles, lumped masses). SciPy's eigenvalue solver computes its
lowest modes in floating point. The certificate gives the masses, the upper triangle of the
stiffness and the four computed mode shapes. The checker computes each residual
``r = K v − μ M v`` exactly and proves that some natural frequency lies in each claimed range
(Weinstein's bound): it never solves an eigenvalue problem.

Results:
- accepted: the four lowest frequencies, each to 6 significant digits;
- refused: the first range shifted above the frequency.

Usage:
    python3 mode_residuals.py            # build, check, print a summary
    python3 mode_residuals.py --write    # also refresh examples/certificates/

Question: Are the natural frequencies my solver computed right?
Topic: How wrong can a computer model be?
"""

from __future__ import annotations

import json
import math
import sys

import numpy as np
from scipy.linalg import eigh

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, check, mode_residuals_certificate, read_fraction,
                         upper_triplets)

#: Steel: Young's modulus (Pa), Poisson's ratio, density (kg/m³).
E_MOD, NU, RHO = 210e9, 0.3, 7850.0
#: The plate: length, height, thickness (m); cells along each side.
LX, LY, T = 0.2, 0.05, 0.01
NX, NY = 20, 5
#: How many of the lowest modes are certified.
MODES = 4


def mesh():
    nodes = [(LX * i / NX, LY * j / NY) for j in range(NY + 1) for i in range(NX + 1)]
    at = lambda i, j: j * (NX + 1) + i  # noqa: E731
    tris = []
    for j in range(NY):
        for i in range(NX):
            a, b, c, d = at(i, j), at(i + 1, j), at(i + 1, j + 1), at(i, j + 1)
            tris += [(a, b, c), (a, c, d)]
    return nodes, tris


def assemble(nodes, tris):
    """Stiffness and lumped masses of plane-stress linear triangles (NumPy arrays)."""
    c = E_MOD / (1 - NU * NU)
    D = np.array([[c, c * NU, 0], [c * NU, c, 0], [0, 0, c * (1 - NU) / 2]])
    n = 2 * len(nodes)
    K, m = np.zeros((n, n)), np.zeros(n)
    for t in tris:
        (x1, y1), (x2, y2), (x3, y3) = (nodes[k] for k in t)
        area = 0.5 * ((x2 - x1) * (y3 - y1) - (x3 - x1) * (y2 - y1))
        b = [y2 - y3, y3 - y1, y1 - y2]
        g = [x3 - x2, x1 - x3, x2 - x1]
        B = np.zeros((3, 6))
        for k in range(3):
            B[0, 2 * k], B[1, 2 * k + 1] = b[k], g[k]
            B[2, 2 * k], B[2, 2 * k + 1] = g[k], b[k]
        B /= 2 * area
        dofs = [2 * t[k] + d for k in range(3) for d in range(2)]
        K[np.ix_(dofs, dofs)] += T * area * B.T @ D @ B
        m[dofs] += RHO * T * area / 3
    return K, m


NODES, TRIS = mesh()
K_ALL, M_ALL = assemble(NODES, TRIS)
# clamp the edge x = 0: keep the other unknowns
FREE = [d for k, (x, _) in enumerate(NODES) if x > 0 for d in (2 * k, 2 * k + 1)]
K = K_ALL[np.ix_(FREE, FREE)]
MASS = M_ALL[FREE].tolist()
TRIP = upper_triplets(K.tolist())
LAM, PHI = eigh(K, np.diag(MASS), subset_by_index=[0, MODES - 1])
SHAPES = [PHI[:, k].tolist() for k in range(MODES)]

GOOD = {"mode_residuals_cantilever": mode_residuals_certificate(
    MASS, TRIP, SHAPES, name="cantilever steel plate, plane stress, 4 lowest modes")}
# the first range moved 1 % above the frequency
F1 = math.sqrt(LAM[0]) / (2 * math.pi)
BAD = {"mode_residuals_cantilever_shifted": mode_residuals_certificate(
    MASS, TRIP, [{"shape": SHAPES[0], "lo": f"{F1 * 1.01:.6g}", "hi": f"{F1 * 1.02:.6g}"}],
    name="cantilever steel plate, range above the first frequency")}


def main() -> int:
    print(f"{len(MASS)} unknowns, {len(TRIP[0])} stiffness entries in the upper triangle")
    inside = True
    for k, d in enumerate(GOOD["mode_residuals_cantilever"]["modes"]):
        lo, hi = float(read_fraction(d["lo"])), float(read_fraction(d["hi"]))
        f = math.sqrt(LAM[k]) / (2 * math.pi)
        inside &= lo <= f <= hi
        print(f"mode {k + 1}: SciPy {f:.6f} Hz, certified range [{lo:.6f}, {hi:.6f}] Hz")
    ok_all = inside
    results = check(list(GOOD.values()) + list(BAD.values()))
    names = list(GOOD) + [f"(should fail) {k}" for k in BAD]
    for name, res in zip(names, results):
        print(f"{name:45s} {res.verdict if res.ok else 'REFUSED: ' + str(res.error)[:110]}")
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
