"""Feedback linearization: the ``feedback-linearization`` certificate.

For a polynomial system ``ẋ = f(x) + g(x) u``, a feedback ``u = α(x) + β(x) v`` and new
coordinates ``z = T(x)`` that make it exactly linear, ``ż = A z + B v``. The Lean checker
checks the identity ``∇T_l · (f + g (α + β v)) = (A T + B v)_l`` as polynomials in ``x`` and
``v`` (``Englib.Control.FeedbackLinearization``); with a gain ``v = K z`` and a
``ctlti-lyapunov`` certificate of ``A + B K``, ``T(x(t))`` decays exponentially.

Polynomials are dicts ``{exponents: coefficient}`` with exponent tuples of length ``n`` (the
states), as in ``sos_lyapunov_certificate``.
"""

from __future__ import annotations

from fractions import Fraction

from ._common import _frac_matrix, _matmul, _rat, ct_lyapunov_certificate

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "feedback_linearization_certificate",
]


def _poly(p: dict) -> list:
    """A polynomial as JSON terms."""
    return [{"c": _rat(Fraction(c)), "e": list(e)} for e, c in p.items() if Fraction(c) != 0]


def feedback_linearization_certificate(f, g, alpha, beta, T, A, B, K=None) -> dict:
    """Build a ``feedback-linearization`` certificate. ``f``: ``n`` polynomials; ``g``:
    ``n × m``; ``alpha``: ``m``; ``beta``: ``m × m``; ``T``: ``r``; ``A`` (``r × r``) and
    ``B`` (``r × m``) the claimed linear dynamics of ``z = T(x)``. With ``K`` (``m × r``),
    also a Lyapunov certificate of ``A + B K`` (from ``ct_lyapunov_certificate``, without its
    ``kind`` and ``A``, which the checker computes) (raises ``ValueError`` when
    ``A + B K`` is not stable)."""
    A, B = _frac_matrix(A), _frac_matrix(B)
    out = {"kind": "feedback-linearization", "f": [_poly(p) for p in f],
           "g": [[_poly(p) for p in row] for row in g], "alpha": [_poly(p) for p in alpha],
           "beta": [[_poly(p) for p in row] for row in beta], "T": [_poly(p) for p in T],
           "A": [[_rat(x) for x in row] for row in A], "B": [[_rat(x) for x in row] for row in B]}
    if K is not None:
        K = _frac_matrix(K)
        BK = _matmul(B, K)
        Acl = [[A[i][j] + BK[i][j] for j in range(len(A))] for i in range(len(A))]
        out["K"] = [[_rat(x) for x in row] for row in K]
        lyap = ct_lyapunov_certificate(Acl)
        out["closedLoop"] = {k: v for k, v in lyap.items() if k not in ("kind", "A")}
    return out
