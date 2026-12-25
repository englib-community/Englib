"""Code verification by the method of manufactured solutions: the ``manufactured-solution``
certificate.

Choose a polynomial solution ``u`` and a linear differential operator ``L = Σ a_k(x) D^α_k``
with polynomial coefficients; ``manufactured_source`` computes the source term ``f = L u``
exactly, and ``manufactured_boundary`` the Dirichlet, Neumann or Robin data on a face of a box.
Give ``f`` and the data to the code, measure its errors against ``u`` on refined meshes, and
``manufactured_solution_certificate`` records the whole study. The Lean checker differentiates
``u`` again by itself and refuses a source that is not ``L u``
(``Englib.Core.Verification.Manufactured``).

Polynomials are dicts ``{exponents: coefficient}`` with exponent tuples (variable 0 first; a
shorter tuple means zeros), as in ``sos_lyapunov_certificate``; ``poly_value`` evaluates one, in
exact fractions or in floats.
"""

from __future__ import annotations

from fractions import Fraction
from typing import Sequence

from ._common import _rat

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "manufactured_boundary",
    "manufactured_solution_certificate",
    "manufactured_source",
    "poly_derivative",
    "poly_product",
    "poly_restriction",
    "poly_value",
]


def _f(x) -> Fraction:
    return Fraction(str(x)) if isinstance(x, float) else Fraction(x)


def _key(e) -> tuple:
    """Exponents without trailing zeros."""
    e = list(e)
    while e and e[-1] == 0:
        e.pop()
    return tuple(e)


def _clean(p) -> dict:
    """A polynomial with exact coefficients, like terms gathered, zero terms dropped."""
    if not isinstance(p, dict):
        p = {(): p}
    out: dict = {}
    for e, c in p.items():
        k = _key(e)
        out[k] = out.get(k, Fraction(0)) + _f(c)
    return {e: c for e, c in out.items() if c != 0}


def _json(p) -> list:
    """A polynomial as JSON terms."""
    return [{"c": _rat(c), "e": list(e)} for e, c in sorted(_clean(p).items())]


def poly_product(p, q) -> dict:
    """The product of two polynomials."""
    out: dict = {}
    for e, c in _clean(p).items():
        for g, d in _clean(q).items():
            n = max(len(e), len(g))
            k = _key(a + b for a, b in zip(e + (0,) * (n - len(e)), g + (0,) * (n - len(g))))
            out[k] = out.get(k, Fraction(0)) + c * d
    return {e: c for e, c in out.items() if c != 0}


def poly_derivative(p, orders: Sequence[int]) -> dict:
    """The derivative of ``p`` with the orders ``orders`` (variable 0 first)."""
    out = _clean(p)
    for i, k in enumerate(orders):
        for _ in range(k):
            new: dict = {}
            for e, c in out.items():
                if i < len(e) and e[i] > 0:
                    new[_key(e[:i] + (e[i] - 1,) + e[i + 1:])] = c * e[i]
            out = new
    return out


def poly_restriction(p, axis: int, at) -> dict:
    """``p`` on the plane ``x_axis = at``: that variable replaced by the number."""
    at = _f(at)
    out: dict = {}
    for e, c in _clean(p).items():
        if axis < len(e):
            c = c * at ** e[axis]
            e = _key(e[:axis] + (0,) + e[axis + 1:])
        out[e] = out.get(e, Fraction(0)) + c
    return {e: c for e, c in out.items() if c != 0}


def poly_value(p, point: Sequence):
    """The value of ``p`` at a point (exact when the point is; floats give a float)."""
    total = 0
    for e, c in _clean(p).items():
        term = c if not any(isinstance(x, float) for x in point) else float(c)
        for x, k in zip(point, e):
            term = term * x ** k
        total = total + term
    return total


def _operator(operator) -> list:
    """Operator terms ``(coefficient, orders)`` with clean coefficients."""
    return [(_clean(a), [int(k) for k in orders]) for a, orders in operator]


def manufactured_source(operator, solution) -> dict:
    """The source term ``f = L u``: ``operator`` is a list of terms ``(coefficient, orders)``,
    the polynomial (or number) ``a`` and the orders of derivation of ``a · D^orders``."""
    out: dict = {}
    for a, orders in _operator(operator):
        for e, c in poly_product(a, poly_derivative(solution, orders)).items():
            out[e] = out.get(e, Fraction(0)) + c
    return {e: c for e, c in out.items() if c != 0}


def manufactured_boundary(solution, box: Sequence[tuple], axis: int, side: str,
                          condition: str = "dirichlet", alpha=None, beta=None) -> dict:
    """The boundary condition of ``solution`` on a face of ``box`` (a ``(lower, upper)`` pair
    per variable), as the certificate writes it, with its data in ``"value"``: ``"dirichlet"``
    (``u``), ``"neumann"`` (the outward normal derivative) or ``"robin"``
    (``alpha · u + beta · ∂u/∂n``)."""
    if side not in ("lower", "upper"):
        raise ValueError(f"side: {side!r} is not 'lower' or 'upper'")
    at = _f(box[axis][0 if side == "lower" else 1])
    normal = -1 if side == "lower" else 1
    if condition == "dirichlet":
        a, b = Fraction(1), Fraction(0)
    elif condition == "neumann":
        a, b = Fraction(0), Fraction(1)
    elif condition == "robin":
        if alpha is None or beta is None:
            raise ValueError("a robin condition needs alpha and beta")
        a, b = _f(alpha), _f(beta)
    else:
        raise ValueError(f"condition: {condition!r} is unknown")
    orders = [0] * axis + [1]
    lhs: dict = {}
    for part, factor in ((_clean(solution), a), (poly_derivative(solution, orders), b * normal)):
        for e, c in part.items():
            lhs[e] = lhs.get(e, Fraction(0)) + factor * c
    face = {"axis": axis, "side": side, "condition": condition,
            "value": _json(poly_restriction(lhs, axis, at))}
    if condition == "robin":
        face["alpha"], face["beta"] = _rat(a), _rat(b)
    return face


def manufactured_solution_certificate(*, variables: Sequence[str], operator, solution,
                                      source=None, box: Sequence[tuple] | None = None,
                                      boundary: Sequence | None = None,
                                      convergence: Sequence[dict] | None = None,
                                      equation: str | None = None) -> dict:
    """A ``manufactured-solution`` certificate.

    ``operator``: terms ``(coefficient, orders)``; ``solution``: the polynomial ``u``;
    ``source``: the source term the code was run with (computed here from ``u`` when left
    out, but pass the one the code used: that is the one to check). ``boundary``: faces as
    ``(axis, side, condition)`` or ``(axis, side, "robin", alpha, beta)``, whose data are
    computed here, or dicts as ``manufactured_boundary`` makes them (with the data the code
    used). ``convergence``: mesh studies, dicts with ``levels`` (``(spacing, error)`` pairs,
    coarse to fine), ``formal_order``, ``tolerance`` and optionally ``quantity``."""
    op = _operator(operator)
    cert = {"kind": "manufactured-solution", "variables": list(variables),
            "operator": [{"coefficient": _json(a), "derivative": orders} for a, orders in op],
            "solution": _json(solution),
            "source": _json(manufactured_source(op, solution) if source is None else source)}
    if box is not None:
        cert["box"] = {"lower": [_rat(_f(lo)) for lo, _ in box],
                       "upper": [_rat(_f(hi)) for _, hi in box]}
    if boundary:
        if box is None:
            raise ValueError("boundary conditions need a box")
        cert["boundary"] = [b if isinstance(b, dict) else
                            manufactured_boundary(solution, box, *b) for b in boundary]
    if convergence:
        studies = []
        for s in convergence:
            study = {"formalOrder": _rat(_f(s["formal_order"])),
                     "tolerance": _rat(_f(s["tolerance"])),
                     "levels": [{"spacing": _rat(_f(h)), "error": _rat(_f(e))}
                                for h, e in s["levels"]]}
            if s.get("quantity") is not None:
                study["quantity"] = s["quantity"]
            studies.append(study)
        cert["convergence"] = studies
    if equation is not None:
        cert["equation"] = equation
    return cert
