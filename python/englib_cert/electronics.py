"""Producers of the certificates of the electronics field (split out of the former single __init__.py;
the public names are re-exported by englib_cert). New producers go in a file of their own."""

from __future__ import annotations


from fractions import Fraction

from ._common import (  # noqa: F401
    _rat,
)

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "amplifier_certificate",
    "divider_certificate",
    "logic_certificate",
    "logic_levels_certificate",
]


def divider_certificate(*, supply, r1_low, r1_high, r2_low, r2_high, low, high,
                        series=None, strict=None) -> dict:
    """A ``divider`` certificate (V, Ω, Ω, Ω, Ω, V, V).

    ``series`` ("E6" to "E96") names the series the resistors are bought from; ``strict``
    refuses resistors outside it instead of warning."""
    c = {"kind": "divider", "supply": _rat(Fraction(supply)), "r1Low": _rat(Fraction(r1_low)), "r1High": _rat(Fraction(r1_high)), "r2Low": _rat(Fraction(r2_low)), "r2High": _rat(Fraction(r2_high)), "low": _rat(Fraction(low)), "high": _rat(Fraction(high))}
    if series is not None:
        c["series"] = series
    if strict is not None:
        c["strict"] = strict
    return c


def logic_levels_certificate(links, *, margin=None) -> dict:
    """A ``logic-levels`` certificate. ``links``: dicts with ``name``, ``driver`` (``vol``,
    ``voh``, ``top``) and ``receiver`` (``vmax`` and ``family`` with ``supply``, or ``vil`` and
    ``vih``). Volts."""
    def rats(d):
        return {k: (v if isinstance(v, str) else _rat(Fraction(v))) for k, v in d.items()}
    out = {"kind": "logic-levels",
           "links": [{"name": l["name"], "driver": rats(l["driver"]),
                      "receiver": rats(l["receiver"])} for l in links]}
    if margin is not None:
        out["margin"] = _rat(Fraction(margin))
    return out


def logic_certificate(inputs: int, left, right) -> dict:
    """A ``logic`` certificate: two circuits, each ``(gates, outputs)``. ``gates`` is a list of the
    two wires each NAND gate reads; wires are numbered, inputs first."""
    circuit = lambda c: {"gates": [list(g) for g in c[0]], "outputs": list(c[1])}
    return {"kind": "logic", "inputs": inputs, "left": circuit(left), "right": circuit(right)}


def amplifier_certificate(*, alone, r, s, tolerance, low, high) -> dict:
    """An ``amplifier`` certificate: resistances ``r`` (to ground) and ``s`` (feedback) with a
    relative ``tolerance``; the gain must lie between ``low`` and ``high``."""
    r, s, t = Fraction(r), Fraction(s), Fraction(tolerance)
    data = {"alone": alone, "rLow": r * (1 - t), "rHigh": r * (1 + t), "sLow": s * (1 - t),
            "sHigh": s * (1 + t), "low": low, "high": high}
    return {"kind": "amplifier", **{k: _rat(Fraction(x)) for k, x in data.items()}}
