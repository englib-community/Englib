"""Requirements with times on recorded signals (signal temporal logic).

A record is a list of sample times and the values of some signals; the requirement is a tree of
operators. The checker decides it with exact fractions (``Englib.Core.Signal.Temporal``): about
the samples only, or, with a rate limit for every signal, about every signal through the samples
that changes no faster than that.
"""

from __future__ import annotations

from fractions import Fraction

from ._common import _rat

__all__ = ["signal_requirement_certificate"]


def _number(v):
    return _rat(Fraction(str(v)))


def _formula(f: dict) -> dict:
    out = {}
    for key, value in f.items():
        if key in ("value", "from", "to"):
            out[key] = _number(value)
        elif key in ("op", "signal"):
            out[key] = value
        elif isinstance(value, dict):
            out[key] = _formula(value)
        else:
            out[key] = [_formula(g) for g in value]
    return out


def signal_requirement_certificate(times, signals: dict, requirement: dict, rates=None,
                                   margin=0) -> dict:
    """Build a ``signal-requirement`` certificate.

    ``times``: the sample times, increasing; ``signals``: ``{name: values}``; ``rates``:
    ``{name: the most it changes per unit of time}``, for every signal or not at all;
    ``margin``: by how much the signals keep, or miss, their limits.

    ``requirement`` is a tree of ``{"op": ...}``:
    ``atLeast`` and ``atMost`` (``signal``, ``value``); ``not`` (``of``); ``and`` and ``or``
    (``of``, a list); ``implies`` (``if``, ``then``); ``always`` and ``eventually`` (``from``,
    ``to``, ``of``); ``once`` and ``historically`` (the same, looking back); ``until`` (``from``, ``to``, ``hold``, ``reach``) and ``since`` (the same, looking back).

    Numbers may be integers, fractions, strings or floats (read as the decimal they print as).
    The checker decides; a requirement that is neither shown to hold nor to be violated is
    refused."""
    if rates is not None and set(rates) != set(signals):
        raise ValueError("give a rate limit for every signal, or none")
    out = []
    for name, values in signals.items():
        signal = {"name": name, "values": [_number(v) for v in values]}
        if rates is not None:
            signal["rate"] = _number(rates[name])
        out.append(signal)
    cert = {"kind": "signal-requirement", "times": [_number(t) for t in times], "signals": out,
            "requirement": _formula(requirement)}
    if margin:
        cert["margin"] = _number(margin)
    return cert
