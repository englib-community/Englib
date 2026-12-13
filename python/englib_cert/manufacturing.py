"""Producers of the certificates of the manufacturing field (split out of the former single __init__.py;
the public names are re-exported by englib_cert). New producers go in a file of their own."""

from __future__ import annotations


from fractions import Fraction

from ._common import (  # noqa: F401
    _rat,
)

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "machines_certificate",
    "queue_certificate",
    "sampling_certificate",
    "schedule_certificate",
]


def machines_certificate(machines, parts) -> dict:
    """A ``machines`` certificate. ``machines``: a dict from name to a list of limits, each a
    dict with ``property`` and optional ``unit``, ``min``, ``max``. ``parts``: dicts with
    ``name``, ``machine`` and ``needs`` (a dict from property to value)."""
    ms = []
    for name, limits in machines.items():
        ls = []
        for lim in limits:
            d = {"property": lim["property"]}
            if lim.get("unit"):
                d["unit"] = lim["unit"]
            for k in ("min", "max"):
                if lim.get(k) is not None:
                    d[k] = _rat(Fraction(lim[k]))
            ls.append(d)
        ms.append({"name": name, "limits": ls})
    return {"kind": "machines", "machines": ms,
            "parts": [{"name": p["name"], "machine": p["machine"],
                       "needs": [{"property": k, "value": _rat(Fraction(v))}
                                 for k, v in p["needs"].items()]} for p in parts]}


def queue_certificate(*, arrive, serve, places: int, lost) -> dict:
    """A ``queue`` certificate: at most the share ``lost`` of the customers finds the line full."""
    q = lambda x: _rat(Fraction(x))
    return {"kind": "queue", "arrive": q(arrive), "serve": q(serve), "places": places,
            "lost": q(lost)}


def sampling_certificate(*, size: int, allowed: int, good, refuse, bad, miss) -> dict:
    """A ``sampling`` certificate: a batch with a share ``good`` of bad parts is refused with a
    chance of at most ``refuse``; one with a share ``bad`` is accepted with at most ``miss``."""
    q = lambda x: _rat(Fraction(x))
    return {"kind": "sampling", "size": size, "allowed": allowed, "good": q(good),
            "refuse": q(refuse), "bad": q(bad), "miss": q(miss)}


def schedule_certificate(duration, before, *, start=None, finish=None, critical=None) -> dict:
    """A ``schedule`` certificate. ``before`` holds pairs ``(i, j)``: task ``i`` ends before ``j``
    starts. The earliest plan and its critical chain are computed unless given."""
    d = [Fraction(x) for x in duration]
    s, last = [Fraction(0)] * len(d), [None] * len(d)
    for _ in d:  # enough passes when there is no loop of dependencies
        for i, j in before:
            if s[i] + d[i] > s[j]:
                s[j], last[j] = s[i] + d[i], i
    end = max(range(len(d)), key=lambda i: s[i] + d[i])
    chain, i = [], end
    while i is not None and len(chain) <= len(d):
        chain.insert(0, i)
        i = last[i]
    s = s if start is None else [Fraction(x) for x in start]
    finish = s[end] + d[end] if finish is None else Fraction(finish)
    return {"kind": "schedule", "duration": [_rat(x) for x in d],
            "before": [list(e) for e in before], "start": [_rat(x) for x in s],
            "finish": _rat(finish), "critical": chain if critical is None else list(critical)}
