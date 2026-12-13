"""Case tables of formulas, and the ``formula-cases`` certificate.

Design rules are often tables of cases: "if λ ≤ 0.2 then …, if 0.2 < λ then …". The checker
proves, with exact numbers, that exactly one case applies at every point of the domain (the
table has no gap and no overlap), that each formula has a range on its region (no division by
zero there), and optionally that it stays within limits, that it increases or decreases with an
input, and that two cases meet without a jump (``Englib.Core.Formula.CaseTable``,
``Englib.Cert.Core.Formula.Cases``).
"""

from __future__ import annotations

from fractions import Fraction
from typing import Sequence

from ._common import Formula, _rat

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "case",
    "formula_cases_certificate",
    "when",
]


def _q(x) -> dict:
    return _rat(Fraction(repr(x)) if isinstance(x, float) else Fraction(x))


def when(input: int, *, gt=None, ge=None, lt=None, le=None) -> dict:
    """A condition on input ``input``: above ``gt`` (or from ``ge``), below ``lt`` (or up to
    ``le``)."""
    c: dict = {"input": int(input)}
    for key, v in (("gt", gt), ("ge", ge), ("lt", lt), ("le", le)):
        if v is not None:
            c[key] = _q(v)
    return c


def case(name: str, conditions: Sequence[dict], formula, *, low=None, high=None) -> dict:
    """A case: its name, its conditions (all must hold), its formula, optional limits."""
    c = {"name": name, "when": list(conditions),
         "formula": formula.tree if isinstance(formula, Formula) else formula}
    if low is not None:
        c["low"] = _q(low)
    if high is not None:
        c["high"] = _q(high)
    return c


def formula_cases_certificate(*, inputs, cases: Sequence[dict], monotone=(), joins=(),
                              split=None) -> dict:
    """A ``formula-cases`` certificate.

    ``inputs`` are ``(name, lo, hi)``. ``monotone`` are ``(input, "increasing" or
    "decreasing", [case numbers] or None for all)``. ``joins`` are ``(case_a, case_b, input,
    value, tolerance)``: where the two cases meet at ``input = value``, their formulas differ by
    at most ``tolerance``."""
    cert: dict = {"kind": "formula-cases",
                  "inputs": [{"name": n, "lo": _q(lo), "hi": _q(hi)} for n, lo, hi in inputs],
                  "cases": list(cases)}
    if monotone:
        cert["monotone"] = []
        for k, direction, sel in monotone:
            m = {"input": int(k), "direction": direction}
            if sel is not None:
                m["cases"] = [int(i) for i in sel]
            cert["monotone"].append(m)
    if joins:
        cert["joins"] = [{"between": [int(a), int(b)], "input": int(k), "at": _q(t),
                          "tolerance": _q(tol)} for a, b, k, t, tol in joins]
    if split is not None:
        cert["split"] = int(split)
    return cert
