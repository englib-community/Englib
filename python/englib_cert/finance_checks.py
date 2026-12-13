"""Producers of finance certificates: bond price (``bond-price``), capital ratio
(``capital-ratio``) and endowment spending (``endowment-spending``)."""

from __future__ import annotations

from fractions import Fraction

from ._common import _rat

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "bond_price_certificate",
    "capital_ratio_certificate",
    "endowment_spending_certificate",
]


def _q(x) -> dict:
    return _rat(Fraction(str(x)) if isinstance(x, float) else Fraction(x))


def bond_price_certificate(*, coupon, face, yield_, years, min_price) -> dict:
    """A ``bond-price`` certificate: one currency, a yearly yield, whole years."""
    return {"kind": "bond-price", "coupon": _q(coupon), "face": _q(face), "yield": _q(yield_),
            "years": int(years), "minPrice": _q(min_price)}


def capital_ratio_certificate(*, capital, exposures, weights, minimum) -> dict:
    """A ``capital-ratio`` certificate: the weights and the minimum come from the prudential
    rules that apply."""
    return {"kind": "capital-ratio", "capital": _q(capital),
            "exposures": [_q(a) for a in exposures], "weights": [_q(w) for w in weights],
            "minimum": _q(minimum)}


def endowment_spending_certificate(*, growth, spending) -> dict:
    """An ``endowment-spending`` certificate: two fractions a year."""
    return {"kind": "endowment-spending", "growth": _q(growth), "spending": _q(spending)}
