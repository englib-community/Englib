"""Producers of the certificates of the electrical field (split out of the former single __init__.py;
the public names are re-exported by englib_cert). New producers go in a file of their own."""

from __future__ import annotations


from dataclasses import dataclass
from fractions import Fraction
from typing import Sequence

from ._common import (  # noqa: F401
    _rat,
    gauss_solve,
)

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "Branch",
    "ac_grid_certificate",
    "cables_certificate",
    "circuit_certificate",
    "pv_string_certificate",
    "storage_certificate",
]


@dataclass(frozen=True)
class Branch:
    """A branch from node ``u`` to node ``v``: resistance ``r > 0``, reactance ``x``, voltage
    source ``(real, imaginary)`` pushing current from ``u`` to ``v``, limit of the current."""

    u: int
    v: int
    r: Fraction
    limit: Fraction
    x: Fraction = Fraction(0)
    source: tuple = (0, 0)


def circuit_certificate(branches: Sequence[Branch], voltage_limits: Sequence, ground: int = 0,
                        injections: dict | None = None) -> dict:
    """A ``circuit`` certificate, solved exactly. ``voltage_limits`` has one entry per node;
    ``injections`` maps a node to ``(real, imaginary)`` current fed in, which leaves at the
    ground. Values are peak values. In direct current leave reactances and imaginary parts out."""
    n = len(voltage_limits)
    J = [[Fraction(0), Fraction(0)] for _ in range(n)]
    for i, (a, b) in (injections or {}).items():
        for k, val in enumerate((Fraction(a), Fraction(b))):
            J[i][k] += val
            J[ground][k] -= val
    # Real and imaginary parts of the node equations: unknowns v_re[i], v_im[i].
    A = [[Fraction(0)] * (2 * n) for _ in range(2 * n)]
    rhs = [J[i // 2][i % 2] for i in range(2 * n)]
    adm = []
    for b in branches:
        r, x = Fraction(b.r), Fraction(b.x)
        if r <= 0:
            raise ValueError(f"branch {b.u}-{b.v}: the resistance must be positive")
        z = r * r + x * x
        g, s = r / z, -x / z
        er, ei = Fraction(b.source[0]), Fraction(b.source[1])
        adm.append((g, s, er, ei))
        for node, sign in ((b.u, 1), (b.v, -1)):
            for other, t in ((b.u, sign), (b.v, -sign)):
                A[2 * node][2 * other] += t * g
                A[2 * node][2 * other + 1] -= t * s
                A[2 * node + 1][2 * other] += t * s
                A[2 * node + 1][2 * other + 1] += t * g
            rhs[2 * node] -= sign * (g * er - s * ei)
            rhs[2 * node + 1] -= sign * (s * er + g * ei)
    free = [d for d in range(2 * n) if d // 2 != ground]
    sol = gauss_solve([[A[r][c] for c in free] for r in free], [rhs[r] for r in free])
    V = [Fraction(0)] * (2 * n)
    for d, val in zip(free, sol):
        V[d] = val
    q = lambda val: _rat(Fraction(val))
    out = []
    for b, (g, s, er, ei) in zip(branches, adm):
        dr = V[2 * b.u] - V[2 * b.v] + er
        di = V[2 * b.u + 1] - V[2 * b.v + 1] + ei
        out.append({"u": b.u, "v": b.v, "r": q(b.r), "x": q(b.x), "eRe": q(er), "eIm": q(ei),
                    "iRe": q(g * dr - s * di), "iIm": q(s * dr + g * di), "limit": q(b.limit)})
    return {"kind": "circuit", "ground": ground, "branches": out,
            "nodes": [{"jRe": q(J[i][0]), "jIm": q(J[i][1]), "vRe": q(V[2 * i]),
                       "vIm": q(V[2 * i + 1]), "limit": q(voltage_limits[i])}
                      for i in range(n)]}


def ac_grid_certificate(buses, lines, *, tolerance, low, high) -> dict:
    """An ``ac-grid`` certificate. ``buses`` is a list of ``(re, im, power)``, with ``power`` either
    ``(active, reactive)`` or ``None`` when it is free; ``lines`` one of ``(u, v, r, x, limit)``."""
    q = lambda x: _rat(Fraction(x))
    return {"kind": "ac-grid", "tolerance": q(tolerance), "low": q(low), "high": q(high),
            "buses": [{"re": q(e), "im": q(f), "active": q(p[0] if p else 0),
                       "reactive": q(p[1] if p else 0), "free": p is None} for e, f, p in buses],
            "lines": [{"u": u, "v": v, "r": q(r), "x": q(x), "limit": q(m)}
                      for u, v, r, x, m in lines]}


def cables_certificate(*, resistivity, length, current, area, max_drop) -> dict:
    """A ``cables`` certificate: one entry per circuit (Ω mm²/m, m, A, mm², V)."""
    def v(xs):
        return [_rat(Fraction(x)) for x in xs]
    return {"kind": "cables", "resistivity": v(resistivity), "length": v(length),
            "current": v(current), "area": v(area), "maxDrop": v(max_drop)}


def pv_string_certificate(*, inverter_max, voc, beta, tref, tmin, modules) -> dict:
    """A ``pv-string`` certificate: V, V, 1/K, °C, °C and the number of modules in series."""
    return {"kind": "pv-string", "inverterMax": _rat(Fraction(inverter_max)),
            "voc": _rat(Fraction(voc)), "beta": _rat(Fraction(beta)), "tref": _rat(Fraction(tref)),
            "tmin": _rat(Fraction(tmin)), "modules": int(modules)}


def storage_certificate(hours, *, into, out, start, reserve, capacity, max_charge, max_discharge,
                        max_bought) -> dict:
    """A ``storage`` certificate. ``hours`` is a list of
    ``(solar, demand, bought, charge, discharge)``, energies per step."""
    q = lambda x: _rat(Fraction(x))
    names = ("solar", "demand", "bought", "charge", "discharge")
    return {"kind": "storage", "into": q(into), "out": q(out), "start": q(start),
            "reserve": q(reserve), "capacity": q(capacity), "maxCharge": q(max_charge),
            "maxDischarge": q(max_discharge), "maxBought": q(max_bought),
            "hours": [{n: q(x) for n, x in zip(names, h, strict=True)} for h in hours]}
