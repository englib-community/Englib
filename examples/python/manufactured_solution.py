#!/usr/bin/env python3
"""Verify three small solvers by the method of manufactured solutions, source terms checked.

Usage:
    python3 manufactured_solution.py            # build, check, print a summary
    python3 manufactured_solution.py --write    # also refresh examples/certificates/

Question: Is the source term of a manufactured solution right, and does the code reach its order?
Topic: How wrong can a computer model be?

A manufactured solution is a function chosen first; the source term is what the equation gives
when the function is put in it. Here the solutions are polynomials, the library computes each
source term and each boundary value exactly, and the checker computes them again: a source with
a sign error is refused before anyone blames the solver. Three finite difference solvers are
then run on refined meshes and their errors against the chosen solutions show their order:

* Poisson's equation in the unit square, ``-u_xx - u_yy = f``, five-point scheme;
* convection, diffusion and reaction on a line with variable coefficients,
  ``-(1 + x/2) u'' + (1 + x) u' + (2 + x²) u = f``, a slope given at the left end;
* the heat equation ``u_t - u_xx / 2 = f`` in one dimension, Crank-Nicolson in time.
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check
from englib_cert.manufactured import (manufactured_boundary,
                                      manufactured_solution_certificate,
                                      manufactured_source, poly_derivative, poly_value)

#: Largest accepted difference between the observed and the formal order.
TOLERANCE = F(1, 10)


def rounded(x: float) -> float:
    """An error as a solver would print it: six significant digits."""
    return float(f"{x:.6g}")


def thomas(lower, diag, upper, rhs):
    """Solve a tridiagonal system (floats)."""
    n = len(diag)
    d, r = diag[:], rhs[:]
    for i in range(1, n):
        m = lower[i] / d[i - 1]
        d[i] -= m * upper[i - 1]
        r[i] -= m * r[i - 1]
    x = [0.0] * n
    x[-1] = r[-1] / d[-1]
    for i in range(n - 2, -1, -1):
        x[i] = (r[i] - upper[i] * x[i + 1]) / d[i]
    return x


# --- 1. Poisson's equation in the unit square -------------------------------------------
# u = x⁴y + x²y³ - 2xy⁴ + 3x - y + 1, not zero on the boundary
P_U = {(4, 1): 1, (2, 3): 1, (1, 4): -2, (1,): 3, (0, 1): -1, (): 1}
P_OP = [(-1, [2, 0]), (-1, [0, 2])]
P_F = manufactured_source(P_OP, P_U)
P_BOX = [(0, 1), (0, 1)]


def poisson_error(n: int) -> float:
    """Largest nodal error of the five-point scheme with ``n`` intervals per side."""
    h, m = 1.0 / n, n - 1
    u = lambda i, j: poly_value(P_U, (i * h, j * h))
    size = m * m
    A = [[0.0] * size for _ in range(size)]
    b = [0.0] * size
    for j in range(1, n):
        for i in range(1, n):
            k = (j - 1) * m + (i - 1)
            A[k][k] = 4.0
            b[k] = h * h * poly_value(P_F, (i * h, j * h))
            for di, dj in ((-1, 0), (1, 0), (0, -1), (0, 1)):
                a, c = i + di, j + dj
                if a in (0, n) or c in (0, n):
                    b[k] += u(a, c)  # the Dirichlet value on the boundary
                else:
                    A[k][(c - 1) * m + (a - 1)] = -1.0
    for k in range(size):  # elimination inside the band, no pivoting (the matrix is definite)
        for r in range(k + 1, min(k + m + 1, size)):
            f = A[r][k] / A[k][k]
            if f:
                for c in range(k, min(k + m + 1, size)):
                    A[r][c] -= f * A[k][c]
                b[r] -= f * b[k]
    x = [0.0] * size
    for k in range(size - 1, -1, -1):
        s = b[k] - sum(A[k][c] * x[c] for c in range(k + 1, min(k + m + 1, size)))
        x[k] = s / A[k][k]
    return max(abs(x[(j - 1) * m + (i - 1)] - u(i, j))
               for j in range(1, n) for i in range(1, n))


P_LEVELS = [(F(1, n), rounded(poisson_error(n))) for n in (4, 8, 16, 32)]
POISSON = manufactured_solution_certificate(
    variables=["x", "y"], operator=P_OP, solution=P_U, source=P_F, box=P_BOX,
    boundary=[(0, "lower", "dirichlet"), (0, "upper", "dirichlet"),
              (1, "lower", "dirichlet"), (1, "upper", "dirichlet")],
    convergence=[{"levels": P_LEVELS, "formal_order": 2, "tolerance": TOLERANCE,
                  "quantity": "largest nodal error of u"}],
    equation="-u_xx - u_yy = f in the unit square, u given on the boundary")

# --- 2. Convection, diffusion and reaction with variable coefficients --------------------
# -(1 + x/2) u'' + (1 + x) u' + (2 + x²) u = f on [0, 1]; -u'(0) and u(1) given
C_EPS = {(): 1, (1,): F(1, 2)}
C_B = {(): 1, (1,): 1}
C_C = {(): 2, (2,): 1}
C_OP = [({e: -c for e, c in C_EPS.items()}, [2]), (C_B, [1]), (C_C, [0])]
C_U = {(5,): 1, (3,): -2, (1,): 1, (): F(1, 2)}
C_F = manufactured_source(C_OP, C_U)
C_BOX = [(0, 1)]
C_BOUNDARY = [manufactured_boundary(C_U, C_BOX, 0, "lower", "neumann"),
              manufactured_boundary(C_U, C_BOX, 0, "upper", "dirichlet")]


def cdr_error(n: int, upwind: bool = False) -> float:
    """Largest nodal error with ``n`` intervals: central differences, or backward differences
    for the convection term (``upwind``, first order). The slope at ``x = 0`` uses a ghost
    node."""
    h = 1.0 / n
    slope = -float(poly_value(poly_derivative(C_U, [1]), (F(0),)))  # the outward slope -u'(0)
    lower, diag, upper, rhs = [], [], [], []
    for i in range(n):  # unknowns u_0 .. u_{n-1}; u_n is given
        x = i * h
        eps, b, c = (poly_value(p, (x,)) for p in (C_EPS, C_B, C_C))
        lo, di, up = -eps / h ** 2, 2 * eps / h ** 2 + c, -eps / h ** 2
        if upwind:
            lo, di = lo - b / h, di + b / h
        else:
            lo, up = lo - b / (2 * h), up + b / (2 * h)
        r = poly_value(C_F, (x,))
        if i == 0:  # ghost node: u_{-1} = u_1 + 2 h (-u'(0))
            up, r = up + lo, r - lo * 2 * h * slope
            lo = 0.0
        if i == n - 1:
            r, up = r - up * poly_value(C_U, (1.0,)), 0.0
        lower.append(lo), diag.append(di), upper.append(up), rhs.append(r)
    sol = thomas(lower, diag, upper, rhs)
    return max(abs(sol[i] - poly_value(C_U, (i * h,))) for i in range(n))


def cdr(upwind: bool = False, boundary=None, formal=2):
    """The certificate of the line problem; ``upwind`` uses the first-order scheme."""
    levels = [(F(1, n), rounded(cdr_error(n, upwind))) for n in (8, 16, 32, 64)]
    return manufactured_solution_certificate(
        variables=["x"], operator=C_OP, solution=C_U, source=C_F, box=C_BOX,
        boundary=C_BOUNDARY if boundary is None else boundary,
        convergence=[{"levels": levels, "formal_order": formal, "tolerance": TOLERANCE,
                      "quantity": "largest nodal error of u"}],
        equation="-(1 + x/2) u'' + (1 + x) u' + (2 + x^2) u = f on [0, 1]")


# --- 3. The heat equation in one dimension ------------------------------------------------
# u_t - u_xx / 2 = f for x and t in [0, 1]; u = (x³ - x⁴)(1 + t³) + x t²
KAPPA = F(1, 2)
H_U = {(3,): 1, (4,): -1, (3, 3): 1, (4, 3): -1, (1, 2): 1}
H_OP = [(1, [0, 1]), (-KAPPA, [2, 0])]
H_F = manufactured_source(H_OP, H_U)
H_BOX = [(0, 1), (0, 1)]


def heat_error(n: int) -> float:
    """Largest nodal error at ``t = 1``: ``n`` intervals in space and ``n`` steps in time,
    Crank-Nicolson (second order in both)."""
    h = dt = 1.0 / n
    k = float(KAPPA)
    r = k * dt / (2 * h * h)
    exact = lambda i, t: poly_value(H_U, (i * h, t))
    u = [exact(i, 0.0) for i in range(n + 1)]
    for step in range(n):
        t0, t1 = step * dt, (step + 1) * dt
        rhs = []
        for i in range(1, n):
            f = (poly_value(H_F, (i * h, t0)) + poly_value(H_F, (i * h, t1))) / 2
            rhs.append(u[i] + r * (u[i - 1] - 2 * u[i] + u[i + 1]) + dt * f)
        rhs[0] += r * exact(0, t1)
        rhs[-1] += r * exact(n, t1)
        inner = thomas([-r] * (n - 1), [1 + 2 * r] * (n - 1), [-r] * (n - 1), rhs)
        u = [exact(0, t1)] + inner + [exact(n, t1)]
    return max(abs(u[i] - exact(i, 1.0)) for i in range(n + 1))


H_LEVELS = [(F(1, n), rounded(heat_error(n))) for n in (4, 8, 16, 32)]


def heat(source=None):
    """The certificate of the heat problem, with the source term given to the solver."""
    return manufactured_solution_certificate(
        variables=["x", "t"], operator=H_OP, solution=H_U,
        source=H_F if source is None else source, box=H_BOX,
        boundary=[(0, "lower", "dirichlet"), (0, "upper", "dirichlet"),
                  (1, "lower", "dirichlet")],  # the last one is the initial condition
        convergence=[{"levels": H_LEVELS, "formal_order": 2, "tolerance": TOLERANCE,
                      "quantity": "largest nodal error of u at t = 1, time step = spacing"}],
        equation="u_t - u_xx / 2 = f, u given at both ends and at t = 0")


# the classic mistake: the diffusion term entered with the wrong sign in the hand computation
_SIGN_ERROR = manufactured_source([(1, [0, 1]), (KAPPA, [2, 0])], H_U)
# the slope at the left end given along +x instead of along the outward normal -x
_INWARD = [{**C_BOUNDARY[0], "value": [{**t, "c": -t["c"]} for t in C_BOUNDARY[0]["value"]]},
           C_BOUNDARY[1]]

GOOD = {"manufactured_solution_poisson": POISSON,
        "manufactured_solution_convection_diffusion": cdr(),
        "manufactured_solution_heat": heat(),
        # right source and data, first-order scheme, claimed as such
        "manufactured_solution_upwind": cdr(upwind=True, formal=1)}
BAD = {"manufactured_solution_sign_error": heat(source=_SIGN_ERROR),
       "manufactured_solution_inward_slope": cdr(boundary=_INWARD),
       # the upwind scheme does not reach second order
       "manufactured_solution_upwind_second_order": cdr(upwind=True)}


def main() -> int:
    for name, levels in (("Poisson", P_LEVELS), ("heat", H_LEVELS)):
        print(f"{name}: errors {[e for _, e in levels]}")
    results = check(list(GOOD.values()) + list(BAD.values()))
    names = list(GOOD) + [f"(should fail) {k}" for k in BAD]
    ok_all = True
    for name, res in zip(names, results):
        print(f"{name:58s} {res.verdict if res.ok else 'REFUSED: ' + str(res.error)}")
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
