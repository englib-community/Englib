"""Producers of the certificates of the finance field (split out of the former single __init__.py;
the public names are re-exported by englib_cert). New producers go in a file of their own."""

from __future__ import annotations


from fractions import Fraction

from ._common import (  # noqa: F401
    _rat,
    irr_bracket,
)

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "break_even_certificate",
    "cash_flow_certificate",
    "loan_certificate",
]


def loan_certificate(*, amount, rate, periods, payment) -> dict:
    """A ``loan`` certificate (money, rate per period, periods, money)."""
    return {"kind": "loan", "amount": _rat(Fraction(amount)), "rate": _rat(Fraction(rate)), "periods": int(periods), "payment": _rat(Fraction(payment))}


def break_even_certificate(*, price, variable_cost, fixed_cost, quantity) -> dict:
    """A ``break-even`` certificate (currency per unit, currency per unit, currency, units)."""
    return {"kind": "break-even", "price": _rat(Fraction(price)), "variableCost": _rat(Fraction(variable_cost)), "fixedCost": _rat(Fraction(fixed_cost)), "quantity": _rat(Fraction(quantity))}


def cash_flow_certificate(cashflows, discount_rate=None, bracket=True) -> dict:
    """A ``cash-flow`` certificate: exact NPV at ``discount_rate`` and, with
    ``bracket=True``, an IRR bracket of width ``10⁻⁶``."""
    cf = [Fraction(c) for c in cashflows]
    cert = {"kind": "cash-flow", "cashflows": [_rat(c) for c in cf]}
    if discount_rate is not None:
        cert["discountRate"] = _rat(Fraction(discount_rate))
    if bracket:
        lo, hi = irr_bracket(cf)
        cert["irrBracket"] = [_rat(lo), _rat(hi)]
    return cert
