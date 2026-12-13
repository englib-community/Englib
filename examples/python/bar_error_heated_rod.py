#!/usr/bin/env python3
"""A heated rod between two walls: how far can a finite element answer be from the true
temperature? The checker proves a bound at every point of the rod, for every exact solution,
with exact fractions. The program that solved the problem is not trusted. All data are invented.

Model: -kA T'' + hP (T - T_air) = q(x) on 0 <= x <= L, T fixed at both walls.
Written as -a u'' + c u = load(x) with u = T, a = kA, c = hP, load = q(x) + hP T_air.

Usage:
    python3 bar_error_heated_rod.py            # build, check, print a summary
    python3 bar_error_heated_rod.py --write    # also refresh examples/certificates/

Question: How far can a finite element answer for a heated rod be from the true one?
Topic: How wrong can a computer model be?
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, bar_error_certificate, check

KA = F(2)          # conductivity times cross-section, W m / K
HP = F(5)          # heat transfer coefficient times perimeter, W / (m K)
T_AIR = F(20)      # air temperature, degrees C
LENGTH = F(1)      # m
T_LEFT, T_RIGHT = F(20), F(80)   # wall temperatures, degrees C
HEAT = [F(0), F(400)]            # heat made in the rod, q(x) = 400 x W/m
LOAD = [HEAT[0] + HP * T_AIR, HEAT[1]]


def solve(n: int) -> tuple[list[F], list[float]]:
    """Linear finite elements on n equal elements (a plain Galerkin program, in floats)."""
    h = LENGTH / n
    xs = [h * i for i in range(n + 1)]
    size = n + 1
    A = [[0.0] * size for _ in range(size)]
    b = [0.0] * size
    for e in range(n):
        x0, x1 = float(xs[e]), float(xs[e + 1])
        he = x1 - x0
        k = float(KA) / he
        m = float(HP) * he / 6
        A[e][e] += k + 2 * m
        A[e + 1][e + 1] += k + 2 * m
        A[e][e + 1] += -k + m
        A[e + 1][e] += -k + m
        q0 = float(LOAD[0]) + float(LOAD[1]) * x0
        q1 = float(LOAD[0]) + float(LOAD[1]) * x1
        b[e] += he * (2 * q0 + q1) / 6
        b[e + 1] += he * (q0 + 2 * q1) / 6
    fixed = {0: float(T_LEFT), n: float(T_RIGHT)}
    for i, v in fixed.items():
        for j in range(size):
            b[j] -= A[j][i] * v
            A[j][i] = 0.0
            A[i][j] = 0.0
        A[i][i] = 1.0
        b[i] = v
    # Gaussian elimination (the matrix is small and tridiagonal).
    for i in range(size):
        for j in range(i + 1, size):
            f = A[j][i] / A[i][i]
            if f:
                for k2 in range(i, size):
                    A[j][k2] -= f * A[i][k2]
                b[j] -= f * b[i]
    u = [0.0] * size
    for i in reversed(range(size)):
        u[i] = (b[i] - sum(A[i][j] * u[j] for j in range(i + 1, size))) / A[i][i]
    return xs, u


def cert(n: int, tol) -> dict:
    xs, u = solve(n)
    u[0], u[-1] = T_LEFT, T_RIGHT   # the end values are exact
    return bar_error_certificate(a=KA, c=HP, load=LOAD, nodes=xs, values=u, tol=tol)


# 40 elements: within 0.5 degrees everywhere. 4 elements cannot be shown within 0.5 degrees.
GOOD = {"bar_error_heated_rod": cert(40, F(1, 2))}
BAD = {"bar_error_heated_rod_coarse": cert(4, F(1, 2))}


def main() -> int:
    results = check(list(GOOD.values()) + list(BAD.values()))
    names = list(GOOD) + [f"(should fail) {k}" for k in BAD]
    ok_all = True
    for name, res in zip(names, results):
        print(f"{name:40s} {res.verdict if res.ok else 'REFUSED: ' + str(res.error)}")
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
