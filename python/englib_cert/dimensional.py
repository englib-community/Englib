"""Dimensional analysis: ``pi-groups``, ``similitude`` and ``normalized-equation`` certificates.

``pi_groups`` finds a complete set of dimensionless groups of quantities given with their units
(Buckingham): the repeating quantities are the first dimensionally independent ones, and each
other quantity makes one group with them, with integer exponents. ``pi_groups_certificate``
writes the groups (found or given), optionally with values of the quantities and ranges of the
groups. ``similitude_certificate`` writes a scale model: the values on the model and on the
prototype, and the prediction of the measured quantity. ``normalized_equation_certificate``
writes an equation ``Σ coefficient · Π quantity^power = 0`` and its normalized form, each
quantity a scale (a product of powers of reference quantities) times a dimensionless value.

Units are read as in ``unit-consistency`` (``englib_cert.units``). Nothing here is trusted: the
checker computes everything again exactly.
"""

from __future__ import annotations

from fractions import Fraction
from math import lcm

from ._common import fraction_text, read_fraction
from .units import _Units

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "normalized_equation_certificate",
    "pi_groups",
    "pi_groups_certificate",
    "similitude_certificate",
]


def _dims(U, unit, width):
    d = U.parse(unit)[1]
    return [Fraction(x) for x in tuple(d) + (0,) * (width - len(d))]


def _rref(rows, ncols):
    """Reduced row echelon form; returns (rows, pivot columns)."""
    M = [list(r) for r in rows]
    piv, r = [], 0
    for c in range(ncols):
        p = next((i for i in range(r, len(M)) if M[i][c] != 0), None)
        if p is None:
            continue
        M[r], M[p] = M[p], M[r]
        pv = M[r][c]
        M[r] = [x / pv for x in M[r]]
        for i in range(len(M)):
            if i != r and M[i][c] != 0:
                f = M[i][c]
                M[i] = [a - f * b for a, b in zip(M[i], M[r])]
        piv.append(c)
        r += 1
    return M[:r], piv


def _integer(v):
    """The smallest integer multiple of a rational vector, with a positive first entry."""
    m = lcm(*(x.denominator for x in v))
    w = [x * m for x in v]
    if next((x for x in w if x != 0), 0) < 0:
        w = [-x for x in w]
    return w


def pi_groups(quantities, units=(), bases=(), repeating=None):
    """A complete set of dimensionless groups of ``quantities`` (``[{"name", "unit"}]``).

    Returns ``(repeating names, groups)``, each group ``{"name": "Π1", "exponents": {...}}``
    with integer exponents: one group per quantity outside the repeating ones, holding it to a
    positive power."""
    U = _Units(bases, units)
    width = len(U.names)
    names = [q["name"] for q in quantities]
    cols = [_dims(U, q["unit"], width) for q in quantities]
    if repeating is None:
        D = [[cols[q][b] for q in range(len(names))] for b in range(width)]
        rep = _rref(D, len(names))[1]
    else:
        rep = [names.index(r) for r in repeating]
    groups = []
    for q in range(len(names)):
        if q in rep:
            continue
        # cols[q] + Σ_j c_j cols[rep[j]] = 0, solved exactly
        A = [[cols[rep[j]][b] for j in range(len(rep))] + [-cols[q][b]] for b in range(width)]
        R, piv = _rref(A, len(rep) + 1)
        if len(rep) in piv:
            raise ValueError(f"{names[q]} cannot be made dimensionless with the repeating "
                             "quantities")
        c = [Fraction(0)] * len(rep)
        for row, p in zip(R, piv):
            c[p] = row[-1]
        v = [Fraction(0)] * len(names)
        v[q] = Fraction(1)
        for j, cj in enumerate(c):
            v[rep[j]] = cj
        w = _integer(v)
        groups.append({"name": f"Π{len(groups) + 1}",
                       "exponents": {names[i]: int(e) for i, e in enumerate(w) if e != 0}})
    return [names[r] for r in rep], groups


def _common(kind, quantities, units, bases):
    c = {"kind": kind}
    if bases:
        c["bases"] = list(bases)
    if units:
        c["units"] = list(units)
    c["quantities"] = list(quantities)
    return c


def _q(v):
    """An exact fraction from a certificate value or a decimal string (``"9.81"``)."""
    return Fraction(v) if isinstance(v, str) else Fraction(read_fraction(v))


def _values(d):
    return {k: fraction_text(_q(v)) for k, v in d.items()}


def pi_groups_certificate(quantities, groups=None, values=None, bounds=None, units=(),
                          bases=(), repeating=None, name=None):
    """A ``pi-groups`` certificate. ``groups`` (``[{"name", "exponents"}]``) are found with
    ``pi_groups`` when not given. ``values`` (``{quantity: value}`` in its unit) and ``bounds``
    (``[{"group", "lower", "upper"}]``, limits optional) are optional."""
    c = _common("pi-groups", quantities, units, bases)
    if groups is None:
        _, groups = pi_groups(quantities, units, bases, repeating)
    c["groups"] = groups
    if repeating is not None:
        c["repeating"] = list(repeating)
    if values is not None:
        c["values"] = _values(values)
    if bounds:
        c["bounds"] = [{k: (fraction_text(_q(v)) if k != "group" else v)
                        for k, v in b.items()} for b in bounds]
    if name:
        c["name"] = name
    return c


def similitude_certificate(quantities, groups, model, prototype, target, prediction=None,
                           unmatched=None, units=(), bases=(), repeating=None, name=None):
    """A ``similitude`` certificate: the values on the ``model`` (all quantities) and on the
    ``prototype`` (all but the ``target``), each in its quantity's unit. The checker computes
    the prediction when the target has exponent ±1 in a group with integer exponents; give it
    otherwise."""
    c = _common("similitude", quantities, units, bases)
    c["groups"] = groups
    if repeating is not None:
        c["repeating"] = list(repeating)
    c["model"] = _values(model)
    c["prototype"] = _values(prototype)
    c["target"] = target
    if prediction is not None:
        c["prediction"] = fraction_text(_q(prediction))
    if unmatched:
        c["unmatched"] = list(unmatched)
    if name:
        c["name"] = name
    return c


def normalized_equation_certificate(quantities, references, scales, terms, reference,
                                    units=(), bases=(), name=None):
    """A ``normalized-equation`` certificate for ``Σ terms = 0``.

    ``scales``: ``{quantity: {reference: integer power}}``; ``terms``: ``[(coefficient,
    {quantity: integer power})]``; ``reference``: ``(coefficient, {reference: power})``, the
    scale the equation is divided by. The normalized coefficients are computed exactly."""
    c = _common("normalized-equation", quantities, units, bases)
    c["references"] = list(references)
    c["scales"] = {q: dict(s) for q, s in scales.items()}
    c["terms"] = [{"coefficient": fraction_text(_q(k)), "factors": dict(f)}
                  for k, f in terms]
    s_num, s_exp = reference
    s_num = _q(s_num)
    c["reference"] = {"coefficient": fraction_text(s_num), "group": dict(s_exp)}
    norm = []
    for k, f in terms:
        g = {}
        for q, a in f.items():
            for r, e in scales[q].items():
                g[r] = g.get(r, 0) + a * e
        for r, e in s_exp.items():
            g[r] = g.get(r, 0) - e
        norm.append({"coefficient": fraction_text(_q(k) / s_num),
                     "group": {r: e for r, e in g.items() if e != 0}})
    c["normalized"] = norm
    if name:
        c["name"] = name
    return c
