"""Producer of ``optimal-design`` certificates: how far a plan of tests is from the best one.

``optimal_plan`` searches for a plan with a great determinant of the information matrix, as shares
of the tests or as a whole number of tests; ``optimal_design_certificate`` proves a lower bound on
the efficiency of any plan, on a list of candidate points or on a whole box; ``relative_efficiency``
compares two plans.

A model is a list of terms, each a list of factor names: ``[]`` the mean, ``["x"]`` a slope,
``["x", "x"]`` a curvature, ``["x", "y"]`` an interaction. The search uses floating point and is not
trusted; the certificate holds exact fractions, and the checker computes everything again.
"""

from __future__ import annotations

import itertools
import math
from fractions import Fraction
from typing import Mapping, Sequence

from ._common import fraction_text, read_fraction

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "OptimalDesignNotShown",
    "optimal_design_certificate",
    "optimal_plan",
    "quadratic_model",
    "relative_efficiency",
]

#: The levels of each factor in the grid of a box where the search may put tests, by the number of
#: factors (3 for more).
GRID_LEVELS = {1: 41, 2: 9, 3: 5}
#: The search stops after this many steps, or when the efficiency is this close to 1.
STEPS, CLOSE = 4000, 1e-7
#: Shares are rounded to this fraction of the tests; smaller ones are dropped.
SHARE = 10000
#: What is given up of the efficiency, one after the other, when the proof on a box needs too many
#: cells.
GIVE_UP = (0, 1e-4, 1e-3, 1e-2, 3e-2, 0.1, 0.3)
#: The most cells of a proof, and the most coefficients in all its cells.
CELLS, COEFFICIENTS = 2000, 100000


class OptimalDesignNotShown(ValueError):
    """The claimed efficiency is not reached. ``point`` is where the fitted value is worst, and
    ``efficiency`` what the plan can be shown to have at most by this method."""

    def __init__(self, message: str, point=None, efficiency=None):
        super().__init__(message)
        self.point, self.efficiency = point, efficiency


def quadratic_model(factors: Sequence[str]) -> list[list[str]]:
    """The full quadratic model: the mean, the slopes, the interactions of two factors, the
    squares."""
    return [[], *([f] for f in factors), *(list(c) for c in itertools.combinations(factors, 2)),
            *([f, f] for f in factors)]


def _exps(names, model):
    return [tuple(list(t).count(n) for n in names) for t in model]


def _row(exps, x):
    return [math.prod((v ** e for v, e in zip(x, es) if e), start=Fraction(1)) for es in exps]


def _inverse(M):
    """The inverse and the determinant (``None, 0`` if there is none)."""
    n = len(M)
    A = [list(r) + [type(M[0][0])(int(i == j)) for j in range(n)] for i, r in enumerate(M)]
    det = type(M[0][0])(1)
    for c in range(n):
        i = max(range(c, n), key=lambda i: abs(A[i][c]))
        if A[i][c] == 0 or (isinstance(det, float) and abs(A[i][c]) < 1e-13):
            return None, 0
        if i != c:
            A[i], A[c] = A[c], A[i]
            det = -det
        det *= A[c][c]
        A[c] = [v / A[c][c] for v in A[c]]
        for i in range(n):
            if i != c and A[i][c] != 0:
                f = A[i][c]
                A[i] = [a - f * b for a, b in zip(A[i], A[c])]
    return [r[n:] for r in A], det


def _info(rows, weights):
    p = len(rows[0])
    M = [[0 * weights[0]] * p for _ in range(p)]
    for r, w in zip(rows, weights):
        for a in range(p):
            if r[a]:
                v = w * r[a]
                for b in range(a, p):
                    M[a][b] += v * r[b]
    for a in range(p):
        for b in range(a):
            M[a][b] = M[b][a]
    return M


def _quad(G, r):
    zero = 0 * r[0]
    return sum((u * sum((g * v for g, v in zip(gr, r)), zero) for u, gr in zip(r, G) if u), zero)


def _domain(factors, candidates):
    """The names, the box (or ``None``) and the candidate points of the search."""
    if isinstance(factors, Mapping):
        names = list(factors)
        box = [tuple(read_fraction(v) for v in factors[n]) for n in names]
        if any(len(b) != 2 or b[0] > b[1] for b in box):
            raise ValueError("factors: a mapping from each name to (low, high)")
    else:
        names, box = list(factors), None
    if candidates is not None:
        pts = [[read_fraction(v) for v in x] for x in candidates]
        if any(len(x) != len(names) for x in pts):
            raise ValueError(f"each candidate needs {len(names)} levels")
        return names, None, pts
    if box is None:
        raise ValueError(
            "give the candidates, or factors as a mapping from each name to (low, high)")
    n = GRID_LEVELS.get(len(names), 3)
    return names, box, [list(x) for x in itertools.product(
        *([a + (b - a) * Fraction(i, n - 1) for i in range(n)] if a < b else [a] for a, b in box))]


def optimal_plan(factors, model: Sequence[Sequence[str]], candidates=None, tests: int | None = None
                 ) -> list[tuple[list[Fraction], Fraction]]:
    """A plan ``[(point, times), ...]`` close to the D-optimal one: the shares of the tests at each
    point, or, with ``tests``, whole numbers of tests with this sum. ``factors`` is a mapping from
    each name to ``(low, high)``, or a list of names with ``candidates``, the points where tests may
    be made. On a box the search uses a grid of points."""
    names, _, pts = _domain(factors, candidates)
    rows = [[float(v) for v in _row(_exps(names, model), x)] for x in pts]
    p, w = len(model), [1.0 / len(pts)] * len(pts)
    live = list(range(len(pts)))
    for step in range(STEPS):
        G, _ = _inverse(_info([rows[i] for i in live], [w[i] for i in live]))
        if G is None:
            raise ValueError("no plan on these points can fit the model")
        d = {i: _quad(G, rows[i]) for i in live}
        if max(d.values()) <= p * (1 + CLOSE):
            break
        for i in live:
            w[i] *= d[i] / p
        if step % 50 == 49:
            live = [i for i in live if w[i] > 1e-7]
    if tests is None:
        out = [(pts[i], Fraction(round(w[i] * SHARE))) for i in live if round(w[i] * SHARE) > 0]
        g = math.gcd(*(int(n) for _, n in out))
        return [(x, n / g) for x, n in out]
    if tests < p:
        raise ValueError(f"{p} terms need at least {p} tests")
    return [(pts[i], Fraction(n)) for i, n in sorted(_whole(rows, w, tests, p).items())]


def _whole(rows, w, tests, p):
    """Whole numbers of tests: the shares rounded, then the best exchanges of one test for
    another."""
    order = sorted(range(len(rows)), key=lambda i: -w[i])
    count = {i: int(w[i] * tests) for i in order}
    for i in sorted(order, key=lambda i: int(w[i] * tests) - w[i] * tests):
        if sum(count.values()) == tests:
            break
        count[i] += 1
    count = {i: n for i, n in count.items() if n}

    def det(c):
        return _inverse(_info([rows[i] for i in c], [float(n) for n in c.values()]))
    G, _ = det(count)
    if G is None:  # spread out until the model can be fitted
        for pick in itertools.combinations(order[:4 * p], p):
            G, _ = det({i: 1 for i in pick})
            if G is not None:
                count = {i: 1 for i in pick}
                count[order[0]] = count.get(order[0], 0) + tests - p
                G, _ = det(count)
                break
        else:
            raise ValueError("no plan found that can fit the model")
    while True:
        dj = [_quad(G, r) for r in rows]
        top, move = 1 + 1e-9, None
        for i in count:
            gi = [sum(g * v for g, v in zip(gr, rows[i])) for gr in G]
            for j in range(len(rows)):
                if j != i:
                    dij = sum(a * b for a, b in zip(gi, rows[j]))
                    gain = (1 + dj[j]) * (1 - dj[i]) + dij * dij
                    if gain > top:
                        top, move = gain, (i, j)
        if move is None:
            return count
        i, j = move
        count[i] -= 1
        count[j] = count.get(j, 0) + 1
        count = {i: n for i, n in count.items() if n}
        G, _ = det(count)


def _plan(tests, k):
    """Points and shares, from ``(point, times)`` pairs, certificate entries, or plain points."""
    out: dict[tuple, Fraction] = {}
    for t in tests:
        if isinstance(t, Mapping):
            x, n = t["at"], t.get("times", 1)
        elif len(t) == 2 and isinstance(t[0], (list, tuple)):
            x, n = t
        else:
            x, n = t, 1
        x, n = tuple(read_fraction(v) for v in x), read_fraction(n)
        if len(x) != k or n <= 0:
            raise ValueError(f"tests: {k} levels each, and a number of tests above 0")
        out[x] = out.get(x, Fraction(0)) + n
    return [list(x) for x in out], list(out.values())


def relative_efficiency(factors: Sequence[str], model, plan, other) -> float:
    """The D-efficiency of ``plan`` relative to ``other``, for the same number of tests: the ratio
    of the determinants to the power ``1/p``. A plan with half the efficiency needs twice the
    tests."""
    names, exps = list(factors), _exps(list(factors), model)
    dets = []
    for q in (plan, other):
        pts, n = _plan(q, len(names))
        dets.append(_inverse(_info([_row(exps, x) for x in pts], [v / sum(n) for v in n]))[1])
    if dets[1] == 0:
        raise ValueError("the other plan cannot fit the model")
    return float(dets[0] / dets[1]) ** (1 / len(exps))


# --- the proof on a box
# --------------------------------------------------------------------------------

def _step(a, b, s):
    return [a * u + b * v for u, v in zip([*s, 0], [0, *s])]


def _nonneg(box, poly) -> bool:
    """The test of the checker (``Optimal.nonnegOn``): no negative Bernstein coefficient."""
    if not box:
        return sum(poly.values()) >= 0
    (a, b), rest = box[0], box[1:]
    n = max((e[0] for e in poly), default=0)
    rows = []
    for e in range(n + 1):
        s = [Fraction(1)]
        for _ in range(e):
            s = _step(a, b, s)
        for _ in range(n - e):
            s = _step(1, 1, s)
        rows.append(s)
    for j in range(n + 1):
        q: dict = {}
        for e, c in poly.items():
            v = c * rows[e[0]][j]
            if v:
                q[e[1:]] = q.get(e[1:], 0) + v
        if not _nonneg(rest, q):
            return False
    return True


def _cells(box, poly):
    """A tree of cells in preorder that proves ``poly >= 0`` on the box, or ``None``."""
    out: list = []
    used, todo = 0, [list(box)]
    each = math.prod(max((e[j] for e in poly), default=0) + 1 for j in range(len(box)))
    most = min(CELLS, max(COEFFICIENTS // each, 1))
    width = [b - a or 1 for a, b in box]
    while todo:
        cell = todo.pop()
        used += 1
        if _nonneg(cell, poly):
            out.append(0)
            continue
        if used + len(todo) > most:
            return None
        x = [(a + b) / 2 for a, b in cell]
        if sum(c * math.prod(v ** k for v, k in zip(x, e)) for e, c in poly.items()) < 0:
            return None
        j = max(range(len(cell)), key=lambda j: (cell[j][1] - cell[j][0]) / width[j])
        a, b = cell[j]
        v = (a + b) / 2
        out.append([j, fraction_text(v)])
        todo.append(cell[:j] + [(v, b)] + cell[j + 1:])
        todo.append(cell[:j] + [(a, v)] + cell[j + 1:])
    return out


def _gap(G, exps, k):
    """``f(x)^T G f(x)`` as a polynomial, the variables that are squares, and its form in them."""
    q: dict = {}
    for a, r in zip(exps, G):
        for b, g in zip(exps, r):
            if g:
                e = tuple(i + j for i, j in zip(a, b))
                q[e] = q.get(e, 0) + g
    q = {e: c for e, c in q.items() if c}
    even = [all(e[j] % 2 == 0 for e in q) for j in range(k)]
    return {tuple(i // 2 if s else i for i, s in zip(e, even)): c for e, c in q.items()}, even


def _square(b):
    a, c = b
    lo = 0 if a <= 0 <= c else min(a * a, c * c)
    return Fraction(lo), max(a * a, c * c)


def optimal_design_certificate(factors, model: Sequence[Sequence[str]], tests, candidates=None,
                               efficiency=None) -> dict:
    """The certificate that no plan on the domain is better than ``tests`` by more than an
    efficiency.

    ``factors`` and ``candidates`` are those of ``optimal_plan``; ``tests`` holds pairs ``(point,
    times)`` or points. Without ``efficiency``, the greatest one that is easily shown is claimed:
    ``p`` over the greatest value of ``f(x)^T M^-1 f(x)`` on the domain, rounded down. The true
    efficiency of the plan may be higher. Raises ``OptimalDesignNotShown`` when ``efficiency`` is
    not reached."""
    names, box, pts = _domain(factors, candidates)
    exps, p, k = _exps(names, model), len(model), len(names)
    points, times = _plan(tests, k)
    for x in points:
        if box is not None and not all(a <= v <= b for v, (a, b) in zip(x, box)) or \
                box is None and x not in pts:
            raise ValueError(f"the test at {[fraction_text(v) for v in x]} is outside the domain")
    G, _ = _inverse(_info([_row(exps, x) for x in points], [n / sum(times) for n in times]))
    if G is None:
        raise ValueError("these tests cannot fit the model: some effects cannot be told apart "
                         "(experiment_certificate says which)")
    worst, d = max(((x, _quad(G, _row(exps, x))) for x in points + pts), key=lambda t: t[1])
    if box is not None:  # climb to a local maximum, on finer and finer steps
        Gf = [[float(v) for v in r] for r in G]
        x = [float(v) for v in worst]
        size = [float(b - a) / 8 for a, b in box]
        best = float(d)
        while max(size) > 1e-6:
            better = None
            for j in range(k):
                for s in (-size[j], size[j]):
                    y = list(x)
                    y[j] = min(max(y[j] + s, float(box[j][0])), float(box[j][1]))
                    v = _quad(Gf, [math.prod(t ** e for t, e in zip(y, es)) for es in exps])
                    if v > best * (1 + 1e-12):
                        best, better = v, y
            if better is None:
                size = [s / 2 for s in size]
            else:
                x = better
        if best > float(d) * (1 + 1e-9):
            worst, d = x, read_fraction(best * (1 + 1e-9))
    top = min(Fraction(p) / d, Fraction(1))
    cert = {"kind": "optimal-design",
            "factors": [{"name": n} if box is None else
                        {"name": n, "low": fraction_text(b[0]), "high": fraction_text(b[1])}
                        for n, b in zip(names, box or names)],
            "model": [list(t) for t in model],
            "tests": [{"at": [fraction_text(v) for v in x], "times": fraction_text(n)}
                      for x, n in zip(points, times)]}
    where = [round(float(v), 6) for v in worst]
    if efficiency is not None and read_fraction(efficiency) > top:
        raise OptimalDesignNotShown(
            f"f(x)^T M^-1 f(x) reaches {float(d):.6g} at {where}: this shows an efficiency of "
            f"{float(top):.6g} at most, not {float(read_fraction(efficiency)):.6g}",
            where, float(top))
    if box is None:
        cert["candidates"] = [[fraction_text(v) for v in x] for x in pts]
        cert["efficiency"] = fraction_text(read_fraction(efficiency) if efficiency is not None else
                                           top if top.denominator <= SHARE else
                                           Fraction(math.floor(top * 10**6), 10**6))
        return cert
    q, even = _gap(G, exps, k)
    cube = [_square(b) if s else b for b, s in zip(box, even)]
    zero = (0,) * k
    tries = [read_fraction(efficiency)] if efficiency is not None else \
        [top] + [Fraction(math.floor(top * 10**6), 10**6) - read_fraction(g) for g in GIVE_UP]
    for e in tries:
        if e <= 0:
            break
        poly = {t: -e * c for t, c in q.items()}
        poly[zero] = poly.get(zero, 0) + p
        if efficiency is None and e == top and (
                top.denominator > SHARE or not _nonneg(cube, poly)):
            continue  # an exact fraction is worth it only when it is short and needs no cells
        cells = _cells(cube, poly)
        if cells is not None:
            if len(cells) > 1:
                cert["cells"] = cells
            cert["efficiency"] = fraction_text(e)
            return cert
    raise OptimalDesignNotShown(
        "no proof found with a reasonable number of cells; "
        f"the efficiency is shown to be {float(top):.6g} at most",
        where, float(top))
