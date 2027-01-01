"""Bounds of linear, second-order cone and semidefinite programs.

A cone program minimises ``cost · x`` over the ``x`` with ``rows · x = values`` in a product of
cones. A solver's dual answer shows a lower bound, and that no cheaper ``x`` exists
(``Englib.Core.Optimization.Cone``).
"""

from __future__ import annotations

from ._common import exact_number, fraction_text

__all__ = ["cone_program_certificate"]


def _list(v):
    return None if v is None else [exact_number(x) for x in v]


def cone_program_certificate(cones, cost, rows, dual=None, point=None, ray=None) -> dict:
    """Build a ``cone-program`` certificate.

    ``cones`` is a list of ``("nonneg", n)``, ``("soc", n)`` and ``("psd", d)`` in the order of
    the coordinates; a ``d × d`` matrix takes ``d * d`` coordinates, row by row, and the rows
    and cost give both symmetric entries. ``rows`` is a list of ``(coefficients, value)`` with
    ``coefficients`` a dictionary from coordinate to number. ``dual`` (one number per row) gives
    a lower bound, ``point`` (one per coordinate) an upper bound, ``ray`` (one per row) shows
    that no point is feasible. Numbers are taken exactly: a solver's floating-point answer has
    to be rounded to fractions that stay inside the cones, so ask the solver for a margin.
    """
    cost = _list(cost)
    rows = [({int(j): exact_number(q) for j, q in c.items()}, exact_number(v)) for c, v in rows]
    cert = {
        "kind": "cone-program",
        "cones": [{"type": t, "size": n} for t, n in cones],
        "cost": [fraction_text(q) for q in cost],
        "rows": [{"coefficients": [[j, fraction_text(q)] for j, q in c.items()],
                  "value": fraction_text(v)} for c, v in rows],
    }
    if dual is not None:
        dual = _list(dual)
        cert["dual"] = [fraction_text(q) for q in dual]
        cert["lower"] = fraction_text(sum(y * v for y, (_, v) in zip(dual, rows)))
    if point is not None:
        point = _list(point)
        cert["point"] = [fraction_text(q) for q in point]
        cert["upper"] = fraction_text(sum(c * x for c, x in zip(cost, point)))
    if ray is not None:
        cert["ray"] = [fraction_text(q) for q in _list(ray)]
    return cert
