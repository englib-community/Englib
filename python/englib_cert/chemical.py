"""Producers of the certificates of the chemical field (split out of the former single __init__.py;
the public names are re-exported by englib_cert). New producers go in a file of their own."""

from __future__ import annotations


from fractions import Fraction

from ._common import (  # noqa: F401
    _rat,
)

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "chemical_equilibrium_certificate",
    "column_certificate",
    "flash_certificate",
]


def chemical_equilibrium_certificate(start, reactant, product, *, constant, bracket=None,
                                     bits: int = 20) -> dict:
    """A ``chemical-equilibrium`` certificate. The bracket is found by halving ``bits`` times, between the
    start and the end of the reaction, unless it is given."""
    s, k = [Fraction(x) for x in start], Fraction(constant)

    def residual(x):
        p, r = Fraction(1), k
        for c, u, v in zip(s, reactant, product):
            p, r = p * (c + (v - u) * x) ** v, r * (c + (v - u) * x) ** u
        return p - r

    lo, hi = bracket if bracket else (Fraction(0), min(c / u for c, u in zip(s, reactant) if u))
    for _ in range(0 if bracket else bits):
        mid = (lo + hi) / 2
        if residual(mid) < 0:
            lo = mid
        else:
            hi = mid
    q = lambda x: _rat(Fraction(x))
    return {"kind": "chemical-equilibrium", "start": [q(x) for x in s], "reactant": list(reactant),
            "product": list(product), "constant": q(k), "lo": q(lo), "hi": q(hi)}


def column_certificate(*, volatility, reflux, feed, top, share, above: int, stages: int) -> dict:
    """A ``column`` certificate: ``above`` of the ``stages`` are above the feed."""
    data = {"volatility": volatility, "reflux": reflux, "feed": feed, "top": top, "share": share}
    return {"kind": "column", **{k: _rat(Fraction(x)) for k, x in data.items()}, "above": above,
            "stages": stages}


def flash_certificate(z, k, *, bits: int = 20, bracket=None) -> dict:
    """A ``flash`` certificate: the share of vapour of a feed ``z`` with equilibrium numbers ``k``
    lies in a bracket, found by halving ``bits`` times unless ``bracket`` is given."""
    z, k = [Fraction(x) for x in z], [Fraction(x) for x in k]
    lo, hi = (Fraction(0), Fraction(1)) if bracket is None else map(Fraction, bracket)
    for _ in range(bits if bracket is None else 0):
        mid = (lo + hi) / 2
        if sum(a * (b - 1) / (1 + mid * (b - 1)) for a, b in zip(z, k)) >= 0:
            lo = mid
        else:
            hi = mid
    return {"kind": "flash", "z": [_rat(x) for x in z], "k": [_rat(x) for x in k],
            "lo": _rat(lo), "hi": _rat(hi)}
