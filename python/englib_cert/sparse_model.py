"""Sparse models from data: ``sparse-model`` certificates.

A model ``y ≈ ∑ᵢ ξᵢ θᵢ(x)`` is chosen from a library of monomials of the measured variables
(``monomials``). ``stlsq`` is the sequentially thresholded least squares of SINDy: fit all the
terms, drop the small coefficients, fit again. The certificate then needs exact numbers:

* the coefficients are refitted on the terms kept (smallest largest residual, a linear
  program) and rounded to fractions; the checker checks every residual exactly;
* a set of terms that cannot fit within the tolerance is proved so by weights on a few points
  (``exclusion``): the dual of the same linear program, made exactly orthogonal to the terms by
  a rational basis of the null space;
* to prove the model irreducible, the model without each of its terms is excluded; to prove it
  the sparsest, every set of fewer terms is covered by excluded sets, each grown as large as it
  can be.

NumPy and SciPy are needed.
"""

from __future__ import annotations

from fractions import Fraction
from itertools import combinations_with_replacement
from typing import Sequence

from ._common import _rat

__all__ = ["exclusion", "monomials", "sparse_model_certificate", "stlsq"]


def monomials(variables: Sequence[str], degree: int):
    """Every monomial of the variables up to ``degree``: a list of ``(name, powers)``."""
    out = []
    for d in range(degree + 1):
        for combo in combinations_with_replacement(range(len(variables)), d):
            powers = [combo.count(v) for v in range(len(variables))]
            name = " ".join(variables[v] + (f"^{k}" if k > 1 else "")
                            for v, k in enumerate(powers) if k) or "1"
            out.append((name, powers))
    return out


def _theta(data, terms):
    rows = []
    for x in data:
        row = []
        for _, powers in terms:
            val = Fraction(1)
            for xv, k in zip(x, powers):
                val *= Fraction(xv) ** k
            row.append(val)
        rows.append(row)
    return rows


def stlsq(theta, y, threshold: float, iterations: int = 10):
    """SINDy's sequentially thresholded least squares: coefficients with the small ones zero."""
    import numpy as np

    A, b = np.array(theta, dtype=float), np.array(y, dtype=float)
    xi = np.linalg.lstsq(A, b, rcond=None)[0]
    for _ in range(iterations):
        small = np.abs(xi) < threshold
        xi[small] = 0
        big = ~small
        if not big.any():
            break
        xi[big] = np.linalg.lstsq(A[:, big], b, rcond=None)[0]
    return xi


def _minimax(theta, y, support):
    """Coefficients on ``support`` with the smallest largest residual (linear program)."""
    import numpy as np
    from scipy.optimize import linprog

    A = np.array([[float(r[i]) for i in support] for r in theta])
    b = np.array([float(v) for v in y])
    n, k = A.shape
    # unknowns: coefficients, then t; |A x - b| <= t
    A_ub = np.vstack([np.hstack([A, -np.ones((n, 1))]), np.hstack([-A, -np.ones((n, 1))])])
    b_ub = np.concatenate([b, -b])
    c = np.zeros(k + 1)
    c[-1] = 1
    res = linprog(c, A_ub=A_ub, b_ub=b_ub, bounds=[(None, None)] * k + [(0, None)],
                  method="highs")
    if res.status != 0:
        raise ValueError(f"the fit failed: {res.message}")
    return res.x[:k], res.x[-1]


def _null_basis(M):
    """A basis of the null space of the rational matrix ``M`` (rows × columns), exactly."""
    rows = [list(r) for r in M]
    ncol = len(rows[0]) if rows else 0
    pivots, r = [], 0
    for c in range(ncol):
        piv = next((i for i in range(r, len(rows)) if rows[i][c] != 0), None)
        if piv is None:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        inv = 1 / rows[r][c]
        rows[r] = [x * inv for x in rows[r]]
        for i in range(len(rows)):
            if i != r and rows[i][c] != 0:
                f = rows[i][c]
                rows[i] = [a - f * b for a, b in zip(rows[i], rows[r])]
        pivots.append(c)
        r += 1
    free = [c for c in range(ncol) if c not in pivots]
    basis = []
    for fcol in free:
        v = [Fraction(0)] * ncol
        v[fcol] = Fraction(1)
        for i, pc in enumerate(pivots):
            v[pc] = -rows[i][fcol]
        basis.append(v)
    return basis


def exclusion(theta, y, U, tolerance):
    """Weights ``[(point, weight)]`` proving that no model made of the terms ``U`` fits within
    ``tolerance``, or None if the linear program finds such a model fits (or nearly)."""
    import numpy as np
    from scipy.optimize import linprog

    eps = Fraction(tolerance)
    n = len(y)
    A = np.array([[float(theta[j][i]) for i in U] for j in range(n)]).reshape(n, len(U))
    b = np.array([float(v) for v in y])
    # max (a - b)ᵀ y with Aᵀ (a - b) = 0, sum(a + b) <= 1, a, b >= 0
    c = np.concatenate([-b, b])
    A_eq = np.hstack([A.T, -A.T]) if U else None
    res = linprog(c, A_ub=np.ones((1, 2 * n)), b_ub=[1], A_eq=A_eq,
                  b_eq=np.zeros(len(U)) if U else None, bounds=(0, None), method="highs")
    if res.status != 0 or -res.fun <= float(eps) * (1 + 1e-9):
        return None
    lam = res.x[:n] - res.x[n:]
    rows = [j for j in range(n) if abs(lam[j]) > 1e-9 * max(abs(lam))]
    M = [[theta[j][i] for j in rows] for i in U]  # Aᵀ restricted to the rows
    basis = _null_basis(M) if U else [[Fraction(int(a == b)) for a in range(len(rows))]
                                       for b in range(len(rows))]
    if not basis:
        return None
    B = np.array([[float(x) for x in v] for v in basis]).T
    coef = np.linalg.lstsq(B, lam[rows], rcond=None)[0]
    w = [sum(Fraction(float(cf)).limit_denominator(10**9) * v[k] for cf, v in zip(coef, basis))
         for k in range(len(rows))]
    lhs = sum(wk * Fraction(y[j]) for wk, j in zip(w, rows))
    if lhs <= eps * sum(abs(wk) for wk in w):
        return None
    return [(j, wk) for j, wk in zip(rows, w) if wk != 0]


def _cover(theta, y, p, need, tolerance):
    """Excluded sets covering every set of at most ``need`` terms; each grown greedily."""
    from itertools import combinations

    sets = []
    for size in range(need, -1, -1):
        for A in combinations(range(p), size):
            if any(set(A) <= set(U) for U, _ in sets):
                continue
            w = exclusion(theta, y, list(A), tolerance)
            if w is None:
                raise ValueError(f"the terms {list(A)} may fit: the model is not the sparsest")
            U = list(A)
            for t in range(p):
                if t not in U:
                    w2 = exclusion(theta, y, U + [t], tolerance)
                    if w2 is not None:
                        U, w = U + [t], w2
            sets.append((sorted(U), w))
    return sets


def sparse_model_certificate(variables: Sequence[str], terms, data, measured, tolerance,
                             coefficients=None, claim: str = "sparsest",
                             threshold: float = 0.05) -> dict:
    """A ``sparse-model`` certificate. ``terms`` is a list of ``(name, powers)`` (see
    ``monomials``). Without ``coefficients``, the model is found by ``stlsq`` and refitted
    exactly. ``claim`` is ``"fits"``, ``"irreducible"`` or ``"sparsest"``."""
    theta = _theta(data, terms)
    y = [Fraction(v) for v in measured]
    eps = Fraction(tolerance)
    p = len(terms)
    if coefficients is None:
        xi = stlsq(theta, y, threshold)
        support = [i for i in range(p) if xi[i] != 0]
        vals, worst = _minimax(theta, y, support)
        if worst > float(eps):
            raise ValueError(f"the terms found fit within {worst:.3g} at best, above the "
                             f"tolerance {float(eps):.3g}")
        coefficients = [Fraction(0)] * p
        for i, v in zip(support, vals):
            coefficients[i] = Fraction(float(v)).limit_denominator(10**6)
    coefficients = [Fraction(c) for c in coefficients]
    support = [i for i in range(p) if coefficients[i] != 0]
    excluded = []
    if claim == "sparsest":
        excluded = _cover(theta, y, p, len(support) - 1, eps)
    elif claim == "irreducible":
        for k in support:
            U = [i for i in support if i != k]
            w = exclusion(theta, y, U, eps)
            if w is None:
                raise ValueError(f"the model may fit without the term {terms[k][0]}")
            excluded.append((U, w))
    q = lambda x: _rat(Fraction(x))
    return {"kind": "sparse-model", "variables": list(variables),
            "terms": [{"name": n, "powers": list(pw)} for n, pw in terms],
            "data": [[q(v) for v in x] for x in data], "measured": [q(v) for v in y],
            "tolerance": q(eps), "coefficients": [q(c) for c in coefficients],
            "excluded": [{"terms": U, "weights": [{"point": j, "weight": q(wk)} for j, wk in w]}
                         for U, w in excluded],
            "claim": claim}
