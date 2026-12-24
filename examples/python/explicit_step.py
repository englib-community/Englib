#!/usr/bin/env python3
"""A stable time step for an explicit simulation of a steel plate. All data are invented.

A steel plate, 200 mm × 50 mm × 10 mm, vibrates freely in its plane (plane stress, linear
triangles, lumped masses), as an explicit program would integrate it with central differences.
The step must stay below ``2 / ω_max``, with ``ω_max`` the highest natural frequency of the mesh;
above it the solution grows without bound.

The certificate gives the masses, the upper triangle of the stiffness matrix and the step. The
checker proves the step stable from a bound on ``ω_max`` it computes in one pass over the
stiffness (``Δt² Σⱼ |Kᵢⱼ| < 4 mᵢ`` for every row).

Results:
- accepted: 90 % of the largest step the row bound proves;
- refused: a step 2 % above the true limit (found here by power iteration: not a proof);
- with ``--write``, the accepted certificate again with its arrays in NumPy files (float64
  masses and stiffness, int32 positions), as a large model would give them.
The row bound is compared with the true limit, and the scheme is run in Python at both steps:
a test of the producer, not a proof; the certificate is the proof.

Usage:
    python3 explicit_step.py            # build, check, print a summary
    python3 explicit_step.py --write    # also refresh examples/certificates/

Question: Is my explicit time step small enough for this mesh?
Topic: How wrong can a computer model be?
"""

from __future__ import annotations

import json
import math
import random
import sys
from fractions import Fraction

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, array_file, check, explicit_step_certificate,
                         row_bound_step, upper_triplets)

#: Steel: Young's modulus (Pa), Poisson's ratio, density (kg/m³).
E_MOD, NU, RHO = 210e9, 0.3, 7850.0
#: The plate: length, height, thickness (m); cells along each side.
LX, LY, T = 0.2, 0.05, 0.01
NX, NY = 20, 5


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
    """Stiffness (dict of the full matrix) and lumped masses of plane-stress linear triangles."""
    c = E_MOD / (1 - NU * NU)
    D = [[c, c * NU, 0], [c * NU, c, 0], [0, 0, c * (1 - NU) / 2]]
    K, m = {}, [0.0] * (2 * len(nodes))
    for t in tris:
        (x1, y1), (x2, y2), (x3, y3) = (nodes[k] for k in t)
        area = 0.5 * ((x2 - x1) * (y3 - y1) - (x3 - x1) * (y2 - y1))
        b = [y2 - y3, y3 - y1, y1 - y2]
        g = [x3 - x2, x1 - x3, x2 - x1]
        B = [[0.0] * 6 for _ in range(3)]
        for k in range(3):
            B[0][2 * k], B[1][2 * k + 1] = b[k], g[k]
            B[2][2 * k], B[2][2 * k + 1] = g[k], b[k]
        B = [[v / (2 * area) for v in row] for row in B]
        DB = [[sum(D[r][s] * B[s][q] for s in range(3)) for q in range(6)] for r in range(3)]
        dofs = [2 * t[k] + d for k in range(3) for d in range(2)]
        for p in range(6):
            for q in range(6):
                v = T * area * sum(B[r][p] * DB[r][q] for r in range(3))
                K[(dofs[p], dofs[q])] = K.get((dofs[p], dofs[q]), 0.0) + v
        for dof in dofs:
            m[dof] += RHO * T * area / 3
    return K, m


NODES, TRIS = mesh()
K, MASS = assemble(NODES, TRIS)
TRIP = upper_triplets(K)
N = len(MASS)


def matvec(x):
    y = [0.0] * N
    for (i, j), v in K.items():
        y[i] += v * x[j]
    return y


def lam_max(iters=3000):
    """The largest eigenvalue of M⁻¹ K, by power iteration (floats: an estimate)."""
    rng = random.Random(1)
    x = [rng.uniform(-1, 1) for _ in range(N)]
    lam = 0.0
    for _ in range(iters):
        y = [v / mi for v, mi in zip(matvec(x), MASS)]
        lam = math.sqrt(sum(v * v for v in y) / sum(v * v for v in x))
        s = max(abs(v) for v in y)
        x = [v / s for v in y]
    return lam


def run(dt, steps=3000):
    """The largest |u| over a run of the scheme from a random start (floats)."""
    rng = random.Random(2)
    u0 = [rng.uniform(-1e-6, 1e-6) for _ in range(N)]
    u1 = list(u0)
    peak = 0.0
    for _ in range(steps):
        f = matvec(u1)
        u2 = [2 * b - a - dt * dt * fi / mi for a, b, fi, mi in zip(u0, u1, f, MASS)]
        u0, u1 = u1, u2
        peak = max(peak, max(abs(v) for v in u2))
        if peak > 1:
            break
    return peak


CRIT = 2 / math.sqrt(lam_max())
ROW = row_bound_step(MASS, TRIP)
GOOD = {"explicit_step_plate": explicit_step_certificate(
    MASS, TRIP, name="steel plate, plane stress, 200 linear triangles")}
OVER = Fraction(CRIT * 1.02)
BAD = {"explicit_step_plate_over": explicit_step_certificate(
    MASS, TRIP, step=Fraction(f"{float(OVER):.3e}"), name="steel plate, step above the limit")}


ARRAYS = "arrays"  # the folder of the NumPy files, beside the certificates


def with_files(c, directory):
    """``c`` with its masses and stiffness in NumPy files written to ``directory/arrays``."""
    (directory / ARRAYS).mkdir(parents=True, exist_ok=True)
    rows, cols, values = TRIP
    out = dict(c)
    out["mass"] = array_file(directory, f"{ARRAYS}/plate_mass.npy", list(MASS))
    out["stiffness"] = {
        "rows": array_file(directory, f"{ARRAYS}/plate_rows.npy", list(rows), "int32"),
        "cols": array_file(directory, f"{ARRAYS}/plate_cols.npy", list(cols), "int32"),
        "values": array_file(directory, f"{ARRAYS}/plate_values.npy", list(values))}
    out["name"] = c["name"] + ", arrays in NumPy files"
    return out


def main() -> int:
    step = Fraction(GOOD["explicit_step_plate"]["step"])
    print(f"{N} unknowns, {len(TRIP[0])} stiffness entries in the upper triangle")
    print(f"true limit 2/ω_max ≈ {CRIT:.4e} s (power iteration); row bound proves {ROW:.4e} s "
          f"({ROW / CRIT:.0%} of it); certified step {float(step):.3e} s")
    print(f"largest |u| over 3000 steps: {run(float(step)):.2e} m at the certified step, "
          f"{run(float(OVER)):.2e} m at 1.02 × the limit")
    ok_all = True
    out = ENGLIB_HOME / "examples" / "certificates"
    if "--write" in sys.argv:
        GOOD["explicit_step_plate_npy"] = with_files(GOOD["explicit_step_plate"], out)
    results = check(list(GOOD.values()) + list(BAD.values()), base=out)
    names = list(GOOD) + [f"(should fail) {k}" for k in BAD]
    for name, res in zip(names, results):
        print(f"{name:40s} {res.verdict if res.ok else 'REFUSED: ' + str(res.error)[:110]}")
        ok_all &= res.ok != name.startswith("(should fail)")
    if "--write" in sys.argv:
        for prefix, certs in (("valid", GOOD), ("invalid", BAD)):
            for name, c in certs.items():
                (out / f"{prefix}_{name}.json").write_text(json.dumps(c) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
