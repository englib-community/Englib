"""Producers of the certificates of the building field (split out of the former single __init__.py;
the public names are re-exported by englib_cert). New producers go in a file of their own."""

from __future__ import annotations


from fractions import Fraction

from ._common import (  # noqa: F401
    _rat,
)

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "bill_certificate",
    "clash_certificate",
    "heat_loss_certificate",
    "reverberation_certificate",
]


def bill_certificate(quantity, price, *, budget) -> dict:
    """A ``bill`` certificate: largest quantity and largest price of each item, and the budget."""
    return {"kind": "bill", "quantity": [_rat(Fraction(x)) for x in quantity],
            "price": [_rat(Fraction(x)) for x in price], "budget": _rat(Fraction(budget))}


def clash_certificate(boxes, clashes) -> dict:
    """A ``clash`` certificate: boxes as ``(lo, hi)`` corners and the list of clashing pairs."""
    return {"kind": "clash", "lo": [[_rat(Fraction(x)) for x in lo] for lo, _ in boxes],
            "hi": [[_rat(Fraction(x)) for x in hi] for _, hi in boxes],
            "clashes": [[int(a), int(b)] for a, b in clashes]}


def reverberation_certificate(*, volume, coefficient, area, max_time) -> dict:
    """A ``reverberation`` certificate (m³, 0 to 1, m², s)."""
    return {"kind": "reverberation", "volume": _rat(Fraction(volume)), "coefficient": [_rat(Fraction(x)) for x in coefficient], "area": [_rat(Fraction(x)) for x in area], "maxTime": _rat(Fraction(max_time))}


def heat_loss_certificate(walls, *, room, cold, extra, heating, dew) -> dict:
    """A ``heat-loss`` certificate. ``walls`` is a list of ``(area, inside, outside, layers)``,
    ``layers`` a list of ``(thickness, conductivity)``."""
    q = lambda x: _rat(Fraction(x))
    return {"kind": "heat-loss", "room": q(room), "cold": q(cold), "extra": q(extra),
            "heating": q(heating), "dew": q(dew),
            "walls": [{"area": q(a), "inside": q(i), "outside": q(o),
                       "layers": [{"thickness": q(t), "conductivity": q(c)} for t, c in ls]}
                      for a, i, o, ls in walls]}
