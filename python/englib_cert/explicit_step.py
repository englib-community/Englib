"""The ``explicit-step`` certificate: a stable time step for explicit dynamics.

Explicit programs integrate ``M ü + K u = 0`` with the central difference scheme and lumped
(diagonal) masses. The step is stable when ``Δt² λ < 4`` for every natural mode ``K φ = λ M φ``.
The checker proves it from a bound it computes in one pass over the stiffness: if
``Δt² Σⱼ |Kᵢⱼ| < 4 mᵢ`` for every row ``i``, the step is stable
(``Englib.Core.Dynamics.CentralDifference``).

The stiffness is given by its upper triangle as three lists (rows, columns, values), as
``scipy.sparse.triu(K).tocoo()`` gives them. Float values are written as the exact values of
their binary64 numbers. For a large model, put the arrays in files (``array_file``).
"""

from __future__ import annotations

import math
from fractions import Fraction

from ._common import _rat

__all__ = ["explicit_step_certificate", "row_bound_step", "upper_triplets"]

#: The step proposed from the row bound is rounded down to this many significant digits.
_DIGITS = 3


def upper_triplets(K):
    """The upper triangle of a symmetric matrix as ``(rows, cols, values)``, without zeros.

    ``K`` is a dense list of rows, a dict ``{(i, j): v}``, or an object with ``tocoo()``
    (a SciPy sparse matrix)."""
    if hasattr(K, "tocoo"):
        C = K.tocoo()
        items = zip(C.row.tolist(), C.col.tolist(), C.data.tolist())
    elif isinstance(K, dict):
        items = ((i, j, v) for (i, j), v in K.items())
    else:
        items = ((i, j, v) for i, row in enumerate(K) for j, v in enumerate(row))
    acc = {}
    for i, j, v in items:
        if i <= j and v != 0:
            acc[(i, j)] = acc.get((i, j), 0) + v
    keys = sorted(acc)
    return [i for i, _ in keys], [j for _, j in keys], [acc[k] for k in keys]


def _row_sums(n, rows, cols, values):
    r = [Fraction(0)] * n
    for i, j, v in zip(rows, cols, values):
        a = abs(Fraction(v))
        r[i] += a
        if i != j:
            r[j] += a
    return r


def row_bound_step(mass, triplets):
    """The largest step the checker's row bound proves stable, ``2 / √(maxᵢ rᵢ / mᵢ)``
    (a float; any smaller step passes)."""
    rows, cols, values = triplets
    r = _row_sums(len(mass), rows, cols, values)
    w = max(float(ri) / float(mi) for ri, mi in zip(r, mass))
    return 2 / math.sqrt(w)


def explicit_step_certificate(mass, triplets, step=True, safety=Fraction(9, 10), name=None):
    """An ``explicit-step`` certificate for lumped masses ``mass`` and the stiffness ``triplets``
    (``upper_triplets``).

    ``step`` is the claimed time step, or ``True`` for ``safety`` times the step of
    ``row_bound_step``, rounded down to three significant digits."""
    rows, cols, values = triplets
    if step is True:
        s = Fraction(row_bound_step(mass, triplets)) * Fraction(safety)
        q = Fraction(10) ** (_DIGITS - 1 - math.floor(math.log10(s)))
        step = Fraction(math.floor(s * q)) / q
    cert = {"kind": "explicit-step", "step": _rat(Fraction(step)),
            "mass": [_rat(Fraction(m)) for m in mass],
            "stiffness": {"rows": list(rows), "cols": list(cols),
                          "values": [_rat(Fraction(v)) for v in values]}}
    if name is not None:
        cert["name"] = name
    return cert
