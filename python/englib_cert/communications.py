"""Producers of the certificates of the communications field (split out of the former single __init__.py;
the public names are re-exported by englib_cert). New producers go in a file of their own."""

from __future__ import annotations


from fractions import Fraction

from ._common import (  # noqa: F401
    _rat,
)

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "erlang_certificate",
    "fibre_certificate",
    "route_certificate",
]


def erlang_certificate(*, traffic, lines, target) -> dict:
    """An ``erlang`` certificate: traffic (erlangs), number of lines, largest blocked share."""
    return {"kind": "erlang", "traffic": _rat(Fraction(traffic)), "lines": int(lines),
            "target": _rat(Fraction(target))}


def fibre_certificate(*, power, attenuation, length, losses, sensitivity, margin) -> dict:
    """A ``fibre`` certificate (dBm, dB/km, km, dB, dBm, dB)."""
    return {"kind": "fibre", "power": _rat(Fraction(power)), "attenuation": _rat(Fraction(attenuation)), "length": _rat(Fraction(length)), "losses": _rat(Fraction(losses)), "sensitivity": _rat(Fraction(sensitivity)), "margin": _rat(Fraction(margin))}


def route_certificate(links, start: int, finish: int, *, route=None) -> dict:
    """A ``route`` certificate. ``links`` is a list of one-way ``(from, to, length)``, lengths not
    negative. The shortest route is found unless it is given; prices are distances from ``start``."""
    links = [(a, b, Fraction(w)) for a, b, w in links]
    n = 1 + max(max(a, b) for a, b, _ in links)
    far = sum(w for _, _, w in links) + 1
    price, last = [far] * n, [None] * n
    price[start] = Fraction(0)
    for _ in range(n):
        for a, b, w in links:
            if price[a] + w < price[b]:
                price[b], last[b] = price[a] + w, a
    if route is None:
        route = [finish]
        while last[route[0]] is not None:
            route.insert(0, last[route[0]])
    return {"kind": "route", "links": [{"a": a, "b": b, "length": _rat(w)} for a, b, w in links],
            "route": list(route), "prices": [_rat(x) for x in price]}
