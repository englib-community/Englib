"""Position control: the ``servo-tracking`` certificate.

A servo follows a planned motion ``r`` of its model (``r[k+1] = A r + B u_ff``) with the
command ``u = u_ff + δ + F (x − r)``, under a load ``d``: ``x[k+1] = A x + B u + E d``. Its
error ``e = x − r`` then follows ``e[k+1] = (A + BF) e + [B E] (δ, d)``, whatever the motion.
The certificate is an invariant ellipsoid of this error system: the Lean checker proves that
every limit on the error (following error, correction ``F e`` of the command) holds at every
step, for every planned motion, when ``|δ|² + |d|² ≤ μ`` (``Englib.Control.Servo``).
"""

from __future__ import annotations

from fractions import Fraction

from ._common import _frac_matrix, _matmul, invariant_ellipsoid_certificate

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "following_bound",
    "servo_certificate",
]


def servo_certificate(A, B, E, F, mu, limits, P=None) -> dict:
    """Build a ``servo-tracking`` certificate. ``A`` (``n × n``), ``B`` (``n × m``), ``E``
    (``n × q``) are the axis, ``F`` (``m × n``) the gain on the error, ``mu`` the bound on
    ``|δ|² + |d|²`` at each step (feedforward error and load), ``limits`` a list of
    ``(name, h, b)``: ``|h · e| ≤ b`` at every step (``h`` picks a state for a following
    error, or is a row of ``F`` for the correction of a command). ``P`` gives the shape of
    the ellipsoid (default: the Lyapunov solution of the error system). Raises
    ``ValueError`` when no certificate is found (the limits too tight for ``mu``)."""
    A, B, E, F = (_frac_matrix(X) for X in (A, B, E, F))
    n = len(A)
    BF = _matmul(B, F)
    Acl = [[A[i][j] + BF[i][j] for j in range(n)] for i in range(n)]
    Bw = [B[i] + E[i] for i in range(n)]
    c = invariant_ellipsoid_certificate(Acl, Bw, limits, Fraction(mu), P)
    q = lambda X: [[{"num": x.numerator, "den": x.denominator} for x in row] for row in X]
    out = {"kind": "servo-tracking", "A": q(A), "B": q(B), "E": q(E), "F": q(F)}
    for k in ("P", "lambda", "kappa", "mu", "LM", "DM", "limits"):
        out[k] = c[k]
    return out


def following_bound(A, B, E, F, mu, state: int, low=Fraction(0), high=Fraction(1),
                    steps: int = 30) -> Fraction:
    """The smallest bound on ``|e_state|`` this construction proves, by bisection between
    ``low`` (not proved) and ``high`` (proved) over ``steps`` halvings; for choosing a
    tolerance before building the certificate."""
    n = len(_frac_matrix(A))
    h = [int(i == state) for i in range(n)]
    def ok(b):
        try:
            servo_certificate(A, B, E, F, mu, [("e", h, b)])
            return True
        except ValueError:
            return False
    low, high = Fraction(low), Fraction(high)
    if not ok(high):
        raise ValueError(f"not even |e_{state}| ≤ {high} is proved")
    for _ in range(steps):
        mid = (low + high) / 2
        if ok(mid):
            high = mid
        else:
            low = mid
    return high
