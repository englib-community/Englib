"""Producer of `linkage` certificates: a planar mechanism keeps its limits at every angle of its
crank. The checker follows the motion and proves it; this module writes the question and turns the
crank in steps, for a drawing or to find a broken limit early."""

from __future__ import annotations

import math

from ._common import _rat, exact_number

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "linkage_certificate",
    "linkage_positions",
    "linkage_variant",
    "path_distance",
]

#: Steps of Newton's method at one angle.
_NEWTON = 30
#: Error of the lengths at which Newton's method stops, compared with the size of the mechanism.
_CLOSED = 1e-10


def _number(x) -> float:
    return float(exact_number(x))


def _solve(A: list[list[float]], b: list[float]) -> list[float]:
    """Solve ``A x = b`` by elimination with row exchanges."""
    n = len(b)
    rows = [list(r) + [x] for r, x in zip(A, b)]
    for c in range(n):
        p = max(range(c, n), key=lambda r: abs(rows[r][c]))
        if abs(rows[p][c]) == 0:
            raise ZeroDivisionError
        rows[c], rows[p] = rows[p], rows[c]
        for r in range(c + 1, n):
            f = rows[r][c] / rows[c][c]
            if f:
                rows[r] = [x - f * y for x, y in zip(rows[r], rows[c])]
    x = [0.0] * n
    for i in reversed(range(n)):
        x[i] = (rows[i][n] - sum(rows[i][j] * x[j] for j in range(i + 1, n))) / rows[i][i]
    return x


def _places(cert: dict, angle: float, x: list[float]) -> dict[str, tuple[float, float]]:
    """All points at one angle (radians), with the joints at ``x``."""
    c, s = math.cos(angle), math.sin(angle)
    out: dict[str, tuple[float, float]] = {}
    k = 0
    for p in cert["points"]:
        if "fixed" in p:
            q = tuple(map(_number, p["fixed"]))
        elif "around" in p:
            (cx, cy), (u, v) = out[p["around"]], map(_number, p["at"])
            q = (cx + u * c - v * s, cy + u * s + v * c)
        elif "start" in p:
            q = (x[k], x[k + 1])
            k += 2
        else:
            (ax, ay), (bx, by) = (out[name] for name in p["on"])
            a, b = map(_number, p["at"])
            q = (ax + a * (bx - ax) - b * (by - ay), ay + a * (by - ay) + b * (bx - ax))
        out[p["name"]] = q
    return out


def _errors(cert: dict, places) -> list[float]:
    """How far each link is from its length (squares), and each guided point from its line."""
    out = []
    for e in cert["links"]:
        (ax, ay), (bx, by) = places[e["from"]], places[e["to"]]
        out.append((ax - bx) ** 2 + (ay - by) ** 2 - _number(e["length"]) ** 2)
    for g in cert.get("guides", []):
        (px, py), (x, y) = places[g["point"]], map(_number, g["through"])
        u, v = map(_number, g["direction"])
        out.append(v * (px - x) - u * (py - y))
    return out


def _joints(cert: dict, angle: float, x: list[float], tight: bool = False) -> list[float]:
    """Newton's method for the joints at one angle, from ``x``; two more steps when ``tight``."""
    left = 2 if tight else 0
    size = max(1e-300, max(_number(e["length"]) for e in cert["links"]) if cert["links"] else 1.0)
    for _ in range(_NEWTON):
        F = _errors(cert, _places(cert, angle, x))
        if max(map(abs, F)) <= _CLOSED * size * size:
            if left == 0:
                return x
            left -= 1
        h = 1e-6 * size
        cols = []
        for j in range(len(x)):
            up, dn = list(x), list(x)
            up[j] += h
            dn[j] -= h
            cols.append([(a - b) / (2 * h) for a, b in zip(
                _errors(cert, _places(cert, angle, up)), _errors(cert, _places(cert, angle, dn)))])
        d = _solve([list(r) for r in zip(*cols)], F)
        x = [a - b for a, b in zip(x, d)]
    raise ZeroDivisionError


def linkage_positions(cert: dict, steps: int = 72) -> list[tuple[float, dict]]:
    """The points of the mechanism at ``steps + 1`` angles of the crank, from the first to the last:
    pairs of an angle in degrees and a dictionary from the name of a point to its place (floating
    point, for a drawing). Raises ``ValueError`` when the loops do not close at some angle."""
    a, b = _number(cert["turn"]["from"]), _number(cert["turn"]["to"])
    x = [v for p in cert["points"] if "start" in p for v in map(_number, p["start"])]
    out = []
    for k in range(steps + 1):
        angle = a + (b - a) * k / steps
        try:
            x = _joints(cert, math.radians(angle), x)
        except (ZeroDivisionError, OverflowError):
            raise ValueError(f"the loops do not close at {angle:g} degrees: the crank is blocked "
                             "there, or a start position is too far off") from None
        out.append((angle, _places(cert, math.radians(angle), x)))
    return out


def linkage_variant(cert: dict, choose) -> dict:
    """One mechanism within the tolerances of a certificate, without tolerances: ``choose()`` gives
    for each size a number from -1 (the smallest allowed) to 1 (the largest). For a drawing of how
    far the tolerances move the mechanism: ``linkage_variant(cert, lambda: random.uniform(-1, 1))``.
    """
    def off(item, key):
        t = _number(item["tolerance"])
        v = item[key]
        return ([_number(x) + t * choose() for x in v] if isinstance(v, (list, tuple))
                else _number(v) + t * choose())

    def pin(item):
        u, v = map(_number, item["at"])
        f = 1 + _number(item["tolerance"]) * choose() / math.hypot(u, v)
        return [f * u, f * v]

    out = dict(cert)
    for group, keys in (("points", ("fixed",)), ("links", ("length",)),
                        ("guides", ("through",))):
        if group in cert:
            out[group] = [
                {k: v if "tolerance" not in x else off(x, k) if k in keys else
                 pin(x) if k == "at" else v
                 for k, v in x.items() if k != "tolerance"} for x in cert[group]]
    return out


def _value(limit: dict, places) -> float:
    """The quantity of a limit."""
    P = [places[name] for name in limit["points"]]
    if limit["type"] == "distance":
        return math.dist(*P)
    if limit["type"] == "position":
        u, v = map(_number, limit["direction"])
        return u * P[0][0] + v * P[0][1]
    (px, py), (vx, vy), (qx, qy) = P
    a, b = (px - vx, py - vy), (qx - vx, qy - vy)
    c = (a[0] * b[0] + a[1] * b[1]) / (math.hypot(*a) * math.hypot(*b))
    return math.degrees(math.acos(max(-1.0, min(1.0, c))))


def path_distance(path: dict, place, angle: float) -> float | None:
    """How far a point at ``place`` is from a wanted path of a certificate at a crank angle in
    degrees, or ``None`` where the path is not asked."""
    corners = [[_number(x) for x in c] for c in path["corners"]]
    timed = len(corners[0]) == 3
    if timed:
        a, b = corners[0][0], corners[-1][0]
    elif "between" in path:
        a, b = map(_number, path["between"])
    else:
        a, b = angle, angle
    turns = [f for f in (angle - 360 * z for z in (-2, -1, 0, 1)) if a <= f <= b]
    if not turns:
        return None
    out = 0.0
    for f in turns:
        best = math.inf
        for p, q in zip(corners, corners[1:]):
            (px, py), (qx, qy) = p[-2:], q[-2:]
            if timed:
                if not p[0] <= f <= q[0]:
                    continue
                s = (f - p[0]) / (q[0] - p[0])
            else:
                u, v = qx - px, qy - py
                s = ((place[0] - px) * u + (place[1] - py) * v) / (u * u + v * v)
                s = max(0.0, min(1.0, s))
            x, y = px + s * (qx - px), py + s * (qy - py)
            best = min(best, math.hypot(place[0] - x, place[1] - y))
        out = max(out, best)
    return out


def _exact(item: dict) -> dict:
    """A copy with every number as the certificate writes it."""
    conv = lambda v: ([conv(x) for x in v] if hasattr(v, "__len__") and not isinstance(v, str) else
                      v if isinstance(v, str) else _rat(exact_number(v)))
    return {k: conv(v) for k, v in item.items()}


def linkage_certificate(points, links, turn=(0, 360), start_within=None, guides=(), limits=(),
                        paths=(), steps: int = 180) -> dict:
    """A ``linkage`` certificate: for every angle of the crank from ``turn[0]`` to ``turn[1]``
    (degrees), the loops close on one continuous branch without a singular position, and every
    limit holds.

    ``points``, ``links``, ``guides``, ``limits`` and ``paths`` are lists of dictionaries, written
    as in the certificate (`docs/kinds/linkage.md`); a link may also be ``(from, to, length)``.
    ``start_within`` is how near the joints must be to their ``start`` at the first angle (a tenth
    of the longest link if not given).

    A link, a fixed point, a point of the crank and a guide may have a ``tolerance``: the claim is
    then about every mechanism within the tolerances. The steps below look at the nominal one only;
    ``linkage_variant`` gives others.

    Raises ``ValueError`` when the loops do not close, or a limit is broken, at one of ``steps``
    angles. Passing them proves nothing: only the checker's answer covers every angle."""
    links = [e if isinstance(e, dict) else dict(zip(("from", "to", "length"), e)) for e in links]
    if start_within is None:
        start_within = max(exact_number(e["length"]) for e in links) / 10
    cert = {"kind": "linkage", "points": [_exact(p) for p in points],
            "links": [_exact(e) for e in links]}
    if guides:
        cert["guides"] = [_exact(g) for g in guides]
    cert["turn"] = _exact(dict(zip(("from", "to"), turn)))
    cert["startWithin"] = _rat(exact_number(start_within))
    if limits:
        cert["limits"] = [_exact(x) for x in limits]
    if paths:
        cert["paths"] = [_exact(x) for x in paths]
    if steps:
        for angle, places in linkage_positions(cert, steps):
            for x in cert.get("limits", []):
                v = _value(x, places)
                if ("min" in x and v < _number(x["min"])) or ("max" in x and v > _number(x["max"])):
                    raise ValueError(f"limit {x['name']!r} is broken: the value is {v:.6g} at "
                                     f"{angle:g} degrees")
            for w in cert.get("paths", []):
                d = path_distance(w, places[w["point"]], angle)
                if d is not None and d > _number(w["within"]):
                    raise ValueError(f"path {w['name']!r} is left: the point is {d:.6g} away at "
                                     f"{angle:g} degrees")
    return cert
