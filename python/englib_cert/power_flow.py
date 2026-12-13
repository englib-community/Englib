"""Producer of ``ac-power-flow`` certificates: a solution of the AC power-flow equations exists
in a box around Newton's answer, and only one, for every load in its range."""

from __future__ import annotations

from fractions import Fraction

from ._common import _frac, _inverse_float, _rat, _solve_float

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = ["power_flow_certificate"]


def _given(bus):
    """The two given ranges of a bus, as in the checker (a pv magnitude becomes its square)."""
    t = bus["type"]
    if t == "slack":
        re, im = bus["voltage"]
        return t, (Fraction(re), Fraction(re)), (Fraction(im), Fraction(im))
    lo, hi = (Fraction(v) for v in bus["active"])
    if t == "pq":
        qlo, qhi = (Fraction(v) for v in bus["reactive"])
        return t, (lo, hi), (qlo, qhi)
    if t == "pv":
        mlo, mhi = (Fraction(v) for v in bus["magnitude"])
        return t, (lo, hi), (mlo * mlo, mhi * mhi)
    raise ValueError(f"power_flow_certificate: unknown bus type {t!r}")


def _mismatch(types, lines, x, p):
    """The ``2n`` equations of the checker at the voltages ``x`` (real parts, then imaginary
    parts) and the given values ``p`` (two per bus), in floating point."""
    n = len(types)
    re, im = x[:n], x[n:]
    net_re, net_im = [0.0] * n, [0.0] * n
    for u, v, r, xl in lines:
        z2 = r * r + xl * xl
        dre, dim = re[u] - re[v], im[u] - im[v]
        a = (r * dre + xl * dim) / z2
        b = (r * dim - xl * dre) / z2
        net_re[u] += a
        net_re[v] -= a
        net_im[u] += b
        net_im[v] -= b
    f1, f2 = [], []
    for i, t in enumerate(types):
        active = re[i] * net_re[i] + im[i] * net_im[i]
        reactive = im[i] * net_re[i] - re[i] * net_im[i]
        s1, s2 = p[2 * i], p[2 * i + 1]
        if t == "slack":
            f1.append(re[i] - s1)
            f2.append(im[i] - s2)
        elif t == "pq":
            f1.append(active - s1)
            f2.append(reactive - s2)
        else:
            f1.append(active - s1)
            f2.append(re[i] ** 2 + im[i] ** 2 - s2)
    return f1 + f2


def _newton(types, lines, x0, p, steps=60):
    """Newton's method in floating point (slopes by central differences)."""
    m = len(x0)
    x = list(x0)

    def jac(xs):
        J = [[0.0] * m for _ in range(m)]
        for j in range(m):
            h = 1e-7 * max(1.0, abs(xs[j]))
            up, dn = list(xs), list(xs)
            up[j] += h
            dn[j] -= h
            fu, fd = _mismatch(types, lines, up, p), _mismatch(types, lines, dn, p)
            for i in range(m):
                J[i][j] = (fu[i] - fd[i]) / (2 * h)
        return J

    for _ in range(steps):
        dx = _solve_float(jac(x), [-v for v in _mismatch(types, lines, x, p)])
        x = [a + b for a, b in zip(x, dx)]
        if max(abs(d) for d in dx) <= 1e-14:
            break
    return x, jac(x)


def power_flow_certificate(buses, lines, *, widen=2, floor=1e-9, digits: int = 12) -> dict:
    """An ``ac-power-flow`` certificate.

    ``buses``: dicts with ``type`` (``"slack"``, ``"pq"`` or ``"pv"``) and what is given:
    ``voltage`` ``(re, im)`` for the slack bus; ``active`` ``(lo, hi)`` and ``reactive``
    ``(lo, hi)`` for a pq bus; ``active`` ``(lo, hi)`` and ``magnitude`` ``(lo, hi)`` for a pv
    bus (powers sent into the grid, so a load is negative; per unit). ``lines``: tuples
    ``(u, v, r, x)``.

    Newton's method solves at the middle of every range, then with each given value at each end
    of its range; the box of each unknown is centred on the middle solution, its half-width
    ``widen`` times the sum of the moves plus ``floor``. None of this is trusted: the checker
    builds the equations itself and runs the Krawczyk test."""
    n = len(buses)
    given = [_given(b) for b in buses]
    types = [t for t, _, _ in given]
    ranges = [r for _, r1, r2 in given for r in (r1, r2)]
    fl = [(u, v, float(r), float(x)) for u, v, r, x in lines]
    mid = [float(lo + hi) / 2 for lo, hi in ranges]
    x0 = [1.0] * n + [0.0] * n
    for i, b in enumerate(buses):
        if b["type"] == "slack":
            x0[i], x0[n + i] = (float(v) for v in b["voltage"])
    x, J = _newton(types, fl, x0, mid)
    move = [0.0] * (2 * n)
    for k, (lo, hi) in enumerate(ranges):
        if lo == hi:
            continue
        mk = [0.0] * (2 * n)
        for end in (lo, hi):
            p = list(mid)
            p[k] = float(end)
            xk, _ = _newton(types, fl, x, p)
            mk = [max(a, abs(b - c)) for a, b, c in zip(mk, xk, x)]
        move = [a + b for a, b in zip(move, mk)]
    den = 10 ** digits
    guess = [_frac(v, den) for v in x]
    half = [Fraction(widen * m + floor * max(1.0, abs(v))).limit_denominator(den)
            for m, v in zip(move, x)]

    def rng(k):
        return [_rat(guess[k] - half[k]), _rat(guess[k] + half[k])]

    out = []
    for i, b in enumerate(buses):
        e = {"type": b["type"]}
        if b["type"] == "slack":
            re, im = b["voltage"]
            e["voltage"] = {"re": _rat(Fraction(re)), "im": _rat(Fraction(im))}
        else:
            e["active"] = [_rat(Fraction(v)) for v in b["active"]]
            key = "reactive" if b["type"] == "pq" else "magnitude"
            e[key] = [_rat(Fraction(v)) for v in b[key]]
        e["re"], e["im"] = rng(i), rng(n + i)
        e["guess"] = [_rat(guess[i]), _rat(guess[n + i])]
        out.append(e)
    return {"kind": "ac-power-flow", "buses": out,
            "lines": [{"u": u, "v": v, "r": _rat(Fraction(r)), "x": _rat(Fraction(x))}
                      for u, v, r, x in lines],
            "inverse": [[_rat(_frac(v, den)) for v in row] for row in _inverse_float(J)]}
