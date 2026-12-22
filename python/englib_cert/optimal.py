"""Optimal state feedback (linear-quadratic regulator) and the ``dlti-lqr`` certificate.

For ``x[k+1] = A x + B u`` and the cost ``Σ (xᵀQx + uᵀRu)``, the best state feedback
``u = F x`` comes from the discrete Riccati equation, computed here in floating point. The
certificate does not trust it: it gives an exact upper bound ``P`` on the cost of the rounded
gain (``P − (A+BF)ᵀP(A+BF) = Q + FᵀRF + εI``, solved exactly), an exact lower bound ``Pl`` on
the cost of every input sequence (the Riccati solution shrunk a little, so that its linear
matrix inequality holds exactly), and the gap ``δ`` with ``(1 + δ)·Pl − P ≽ 0``. The Lean
checker proves the three bounds (``Englib.Control.LQR``).
"""

from __future__ import annotations

from fractions import Fraction
from typing import Sequence

from ._common import read_fraction, _frac_matrix, _ldl_psd, _matmul, _rat, _transpose, dlyap_exact, ldl

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "dare",
    "lqr_certificate",
    "lqr_cost_bounds",
    "lqr_gain",
]

#: Riccati iterations at most, and the relative change at which they stop.
RICCATI_ITERATIONS, RICCATI_TOLERANCE = 100000, 1e-13
#: Significant digits kept when the floating-point gain and ``Pl`` are rounded to fractions.
ROUND_DIGITS = 9
#: The margin ``ε`` of the upper bound: ``P`` solves the closed-loop equation with ``Q + εI``.
UPPER_EPSILON = Fraction(1, 10**9)
#: Relative shrinkages of the Riccati solution tried for the lower bound, smallest first.
LOWER_SHRINKS = (Fraction(1, 10**7), Fraction(1, 10**6), Fraction(1, 10**5), Fraction(1, 10**4),
                 Fraction(1, 10**3))
#: Gaps tried, after the estimate, by doubling at most this many times.
GAP_DOUBLINGS = 60


def _round(x: float, digits: int = ROUND_DIGITS) -> Fraction:
    """``x`` rounded to ``digits`` significant digits, as a fraction."""
    return Fraction(f"{x:.{digits - 1}e}") if x else Fraction(0)


def _inv(M: list[list[float]]) -> list[list[float]]:
    """Inverse of a small square matrix (Gauss–Jordan with partial pivoting)."""
    n = len(M)
    W = [list(map(float, row)) + [float(i == j) for j in range(n)] for i, row in enumerate(M)]
    for c in range(n):
        p = max(range(c, n), key=lambda r: abs(W[r][c]))
        if W[p][c] == 0:
            raise ValueError("singular matrix")
        W[c], W[p] = W[p], W[c]
        piv = W[c][c]
        W[c] = [v / piv for v in W[c]]
        for r in range(n):
            if r != c and W[r][c]:
                f = W[r][c]
                W[r] = [a - f * b for a, b in zip(W[r], W[c])]
    return [row[n:] for row in W]


def _add(X, Y, s=1):
    """`X + s·Y`, entrywise (exact when the entries are fractions)."""
    return [[a + s * b for a, b in zip(r, q)] for r, q in zip(X, Y)]


def dare(A, B, Q, R) -> list[list[float]]:
    """The stabilising solution ``P`` of the discrete Riccati equation
    ``P = Q + AᵀPA − AᵀPB (R + BᵀPB)⁻¹ BᵀPA``, in floating point (value iteration from
    ``P = Q``). Raises ``ValueError`` when it does not converge (the pair ``A``, ``B`` is
    not stabilisable, or ``Q`` does not see an unstable mode)."""
    f = lambda X: [[float(v) for v in row] for row in X]
    A, B, Q, R = f(A), f(B), f(Q), f(R)
    T = _transpose
    P = Q
    for _ in range(RICCATI_ITERATIONS):
        AtP = _matmul(T(A), P)
        AtPB = _matmul(AtP, B)
        S = _add(R, _matmul(_matmul(T(B), P), B))
        Pn = _add(_add(Q, _matmul(AtP, A)), _matmul(_matmul(AtPB, _inv(S)), T(AtPB)), -1.0)
        diff = max(abs(a - b) for r, q in zip(Pn, P) for a, b in zip(r, q))
        size = max(abs(a) for r in Pn for a in r) or 1.0
        P = [[(a + b) / 2 for a, b in zip(r, q)] for r, q in zip(Pn, T(Pn))]
        if diff <= RICCATI_TOLERANCE * size:
            return P
    raise ValueError("the Riccati iteration does not converge: is (A, B) stabilisable?")


def lqr_gain(A, B, Q, R) -> list[list[float]]:
    """The optimal gain ``F = −(R + BᵀPB)⁻¹ BᵀPA`` (the command is ``u = F x``), in floating
    point."""
    P = dare(A, B, Q, R)
    f = lambda X: [[float(v) for v in row] for row in X]
    A, B, R = f(A), f(B), f(R)
    T = _transpose
    S = _add(R, _matmul(_matmul(T(B), P), B))
    return [[-v for v in row] for row in _matmul(_inv(S), _matmul(_matmul(T(B), P), A))]


def _lower_block(A, B, Q, R, P):
    """``[[Q + AᵀPA − P, AᵀPB], [BᵀPA, R + BᵀPB]]``, exactly."""
    T = _transpose
    n, m = len(A), len(B[0])
    AtP = _matmul(T(A), P)
    TL = _add(_add(Q, _matmul(AtP, A)), P, -1)
    TR = _matmul(AtP, B)
    BR = _add(R, _matmul(_matmul(T(B), P), B))
    return [TL[i] + TR[i] for i in range(n)] + [T(TR)[j] + BR[j] for j in range(m)]


def _ldl_inputs_first(M, n: int):
    """``M = L·diag(D)·Lᵀ`` for the lower-bound block, pivoting on the inputs first (their
    block ``R + BᵀPB`` is positive definite), then the states; the rows of ``L`` are put
    back in the order states, inputs, which the checker reads (any factor is a proof)."""
    k = len(M)
    order = list(range(n, k)) + list(range(n))
    L, D = _ldl_psd([[M[i][j] for j in order] for i in order])
    back = [0] * k
    for pos, i in enumerate(order):
        back[i] = pos
    return [L[back[i]] for i in range(k)], D


def _sub_scaled(Pl, P, g):
    """``(1 + g)·Pl − P``."""
    return [[(1 + g) * a - b for a, b in zip(r, q)] for r, q in zip(Pl, P)]


def _gap_estimate(Pl, P) -> float:
    """The largest ``xᵀPx / xᵀPl x``, minus one, in floating point (power iteration on
    ``Pl⁻¹P``)."""
    f = lambda X: [[float(v) for v in row] for row in X]
    M = _matmul(_inv(f(Pl)), f(P))
    x = [1.0] * len(M)
    lam = 0.0
    for _ in range(1000):
        y = [sum(a * b for a, b in zip(row, x)) for row in M]
        lam = max(abs(v) for v in y) or 1.0
        x = [v / lam for v in y]
    return max(lam - 1.0, 0.0)


def lqr_certificate(A, B, Q, R, F=None) -> dict:
    """Build a ``dlti-lqr`` certificate for the gain ``F`` (``m × n``, the command is
    ``u = F x``; default: the optimal gain, rounded): its cost is at most ``x₀ᵀPx₀``, no
    input sequence costs less than ``x₀ᵀPl x₀`` (with its end state), and ``F`` costs at most
    ``1 + gap`` times the best. Raises ``ValueError`` when ``A + BF`` is not stable or no
    lower bound is found."""
    A, B, Q, R = (_frac_matrix(X) for X in (A, B, Q, R))
    n, m = len(A), len(B[0])
    if F is None:
        F = [[_round(v) for v in row] for row in lqr_gain(A, B, Q, R)]
    F = _frac_matrix(F)
    T = _transpose
    Acl = _add(A, _matmul(B, F))
    W = _add(Q, _matmul(_matmul(T(F), R), F))
    W = [[w + UPPER_EPSILON * (i == j) for j, w in enumerate(row)] for i, row in enumerate(W)]
    P = dlyap_exact(Acl, W)
    try:
        L0, D0 = ldl(P)
    except ValueError:
        raise ValueError("no certificate: the closed loop A + BF is not stable") from None
    eye = [[Fraction(int(i == j)) for j in range(n)] for i in range(n)]
    LU, DU = eye, [UPPER_EPSILON] * n
    Pstar = dare(A, B, Q, R)
    for shrink in LOWER_SHRINKS:
        Pl = [[_round(v * (1 - float(shrink))) for v in row] for row in Pstar]
        Pl = [[(Pl[i][j] + Pl[j][i]) / 2 for j in range(n)] for i in range(n)]
        try:
            LL, DL = _ldl_inputs_first(_lower_block(A, B, Q, R, Pl), n)
            break
        except ValueError:
            continue
    else:
        raise ValueError("no lower bound found: is Q positive definite?")
    gap = _round(_gap_estimate(Pl, P) * 1.01 + 1e-12, 3)
    for _ in range(GAP_DOUBLINGS):
        try:
            LG, DG = _ldl_psd(_sub_scaled(Pl, P, gap))
            break
        except ValueError:
            gap = 2 * gap if gap else Fraction(1, 10**12)
    else:
        raise ValueError("no gap found")
    q = lambda X: [[_rat(x) for x in row] for row in X]
    v = lambda d: [_rat(x) for x in d]
    return {"kind": "dlti-lqr", "A": q(A), "B": q(B), "Q": q(Q), "R": q(R), "F": q(F),
            "P": q(P), "Pl": q(Pl), "gap": _rat(gap), "L0": q(L0), "D0": v(D0),
            "LU": q(LU), "DU": v(DU), "LL": q(LL), "DL": v(DL), "LG": q(LG), "DG": v(DG)}


def lqr_cost_bounds(cert: dict, x0: Sequence) -> tuple[Fraction, Fraction]:
    """``(x₀ᵀ Pl x₀, x₀ᵀ P x₀)`` of a certificate: no controller that brings the state to rest
    costs less than the first; the certified gain costs at most the second."""
    x = [Fraction(v) for v in x0]
    def quad(M):
        M = [[read_fraction(e) for e in row] for row in M]
        return sum((x[i] * M[i][j] * x[j] for i in range(len(x)) for j in range(len(x))),
                   Fraction(0))
    return quad(cert["Pl"]), quad(cert["P"])
