"""Producer of ``few-tests-validation`` certificates: a bound of a quantity, or of the error of a
model, over a whole box of inputs, from a few tests and an assumed range of slopes along each input.

``few_tests_certificate`` writes the certificate, or raises ``FewTestsNotShown`` with the point where
the tests say the least (the most useful next test), or ``FewTestsContradiction`` when two tests show
that the assumed slopes are wrong. ``few_tests_bounds`` gives the best bounds that the tests show,
``few_tests_range`` those at one point, and ``few_tests_plan`` how many tests a claim would need, and
where, before any is made.

Inputs and tests are written as in the certificate (``docs/kinds/few-tests-validation.md``). Pure
Python, exact fractions; nothing here is trusted: the checker computes everything again.
"""

from __future__ import annotations

import heapq
import itertools
import math
from dataclasses import dataclass
from fractions import Fraction
from typing import Callable, Sequence

from ._common import fraction_text, read_fraction
from .units import _Units

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "FewTestsContradiction",
    "FewTestsNotShown",
    "FewTestsPlan",
    "few_tests_bounds",
    "few_tests_certificate",
    "few_tests_plan",
    "few_tests_range",
]

INF = math.inf
#: The search for the worst point stops when it is known to this share of the spread of the bounds,
#: or after this many cells.
WORST_GAP, WORST_CELLS = 1e-3, 6000
#: The point given is a plainer one when the bound there is lower by at most this share of the most
#: that the slopes add to a test.
TIDY_SHARE = 0.02
#: A cut that leaves at least this share of a cell to one test is taken before halving the cell.
PEEL_SHARE = 0.3


class FewTestsNotShown(ValueError):
    """The tests do not show the claim. ``point`` is where the bound they give is farthest beyond the
    claim: **the most useful next test**; ``value`` is the bound there (``inf`` if there is none),
    ``side`` is ``"high"`` or ``"low"``. ``breaks`` is ``True`` when some function with the assumed
    slopes agrees with all the tests and breaks the claim there, so that no better evidence exists
    without a new test, and ``None`` when that is not known. With groups, ``point`` holds the values
    of the groups and ``inputs`` quantities of the domain that give them (``None`` if none was
    found)."""

    def __init__(self, message, point, value, side, breaks, inputs=None):
        super().__init__(message)
        self.point, self.value, self.side = point, value, side
        self.breaks, self.inputs = breaks, inputs


class FewTestsContradiction(ValueError):
    """Two tests, ``pair``, that no quantity with the assumed slopes can both give."""

    def __init__(self, message, pair):
        super().__init__(message)
        self.pair = pair


@dataclass
class FewTestsPlan:
    """How many tests a claim needs if each result is as predicted. ``count`` tests suffice, at
    ``points`` (``None`` when they are more than the limit asked for); no plan at all can do with
    fewer than ``at_least``."""

    count: int
    points: list | None
    at_least: int


def _q(v) -> Fraction:
    return v if isinstance(v, Fraction) else read_fraction(v)


def _rise(s, h):
    """The most the quantity can rise when an input moves by ``h``."""
    if h > 0:
        return s[1] * h if s[1] != INF else INF
    if h < 0:
        return s[0] * h if s[0] != -INF else INF
    return 0


def _rise_in(s, p, q):
    return max(_rise(s, p), _rise(s, q))


def _neg(slopes):
    return [(-b, -a) for a, b in slopes]


class _Side:
    """One side of the claim, ``f <= H``: slopes, and for each test its box and greatest value."""

    def __init__(self, slopes, tests, number=Fraction):
        fix = (lambda v: v) if number is Fraction else float
        self.slopes = [(fix(a), fix(b)) for a, b in slopes]  # infinite ends are floats in both
        self.tests = [([(fix(a), fix(b)) for a, b in box], fix(hi)) for box, hi in tests]

    def costs(self, i, cell):
        box = self.tests[i][0]
        return [_rise_in(s, c[0] - r[1], c[1] - r[0])
                for s, c, r in zip(self.slopes, cell, box)]

    def at(self, x):
        """The bound at the point ``x``: the least over the tests."""
        cell = [(v, v) for v in x]
        return min(hi + sum(self.costs(i, cell)) for i, (_, hi) in enumerate(self.tests))

    def look(self, i, cell):
        """Points of the cell where its bound may be highest: the corner farthest from test ``i``,
        the same a little inside (at a test itself the bound may drop), and the middle."""
        far = [q if _rise(s, q - r[0]) >= _rise(s, p - r[1]) else p for s, (p, q), r in
               zip(self.slopes, cell, self.tests[i][0])]
        mid = [(p + q) / 2 for p, q in cell]
        return far, [v + (m - v) / 16 for v, m in zip(far, mid)], mid

    def low(self, i, j, cell):
        """The least cost of test ``i`` along input ``j`` at a point of the cell."""
        (p, q), (lo, hi) = cell[j], self.tests[i][0][j]
        s = self.slopes[j]
        return min(_rise_in(s, x - hi, x - lo)
                   for x in {p, q, min(max(lo, p), q), min(max(hi, p), q)})

    def least(self, i, cell):
        """The least bound that test ``i`` gives at a point of the cell."""
        return self.tests[i][1] + sum(self.low(i, j, cell) for j in range(len(cell)))

    def spread(self, i, j, cell):
        """How much the cost of test ``i`` along input ``j`` varies inside the cell."""
        (p, q), (lo, hi) = cell[j], self.tests[i][0][j]
        top = _rise_in(self.slopes[j], p - hi, q - lo)
        return top - self.low(i, j, cell) if top != INF else INF

    def level(self, i, j, room):
        """The interval of input ``j`` where test ``i`` costs at most ``room`` along it."""
        (a, b), (lo, hi) = self.slopes[j], self.tests[i][0][j]
        u, v = -INF, INF
        if room >= 0:
            if b > 0:
                v = 0 if b == INF else room / b
            if a < 0:
                u = 0 if a == -INF else room / a
        elif b < 0:
            u = room / b
        elif a > 0:
            v = room / a
        else:
            return None
        return (u if u == -INF else hi + u), (v if v == INF else lo + v)


def _tidy(x, width, up):
    """``x`` rounded up or down to a short decimal, by at most 1/50 of ``width``."""
    step = Fraction(10) ** math.floor(math.log10(width / 50))
    return (math.ceil(x / step) if up else math.floor(x / step)) * step


class _TooMany(Exception):
    pass


def _cover(side: _Side, dom, H, max_cells):
    """The cells that prove ``f <= H``, in preorder, and ``None``; or ``None`` and a point of the
    domain with a bound above ``H``. Raises ``_TooMany`` when it gives up.

    The search runs in floating point, with only the tests that can still help in each cell; every cell
    it proves and every point it refuses is then computed exactly."""
    rough = _Side(side.slopes, side.tests, float)
    h = float(H)
    near = h + 1e-9 * max(1.0, abs(h), *(abs(t[1]) for t in rough.tests))
    out, left = [], max_cells
    todo = [(list(dom), range(len(side.tests)))]
    while todo:
        cell, use = todo.pop()
        fcell = [(float(p), float(q)) for p, q in cell]
        rows = {i: rough.costs(i, fcell) for i in use}
        sums = {i: rough.tests[i][1] + sum(r) for i, r in rows.items()}
        best = min(use, key=sums.__getitem__)
        if sums[best] <= near and side.tests[best][1] + sum(side.costs(best, cell)) <= H:
            out.append(best)
            continue
        left -= 1
        if left < 0:
            raise _TooMany
        for x in side.look(best, cell):
            fx = [(float(v), float(v)) for v in x]
            if min(rough.tests[i][1] + sum(rough.costs(i, fx)) for i in use) > h and side.at(x) > H:
                return None, x
        use = [i for i in use if rough.least(i, fcell) <= near] or [best]
        out.append(_cut(side, rough, cell, fcell, {i: rows[i] for i in use}, sums, H))
        j, v = out[-1]
        below, above = list(cell), list(cell)
        below[j], above[j] = (cell[j][0], v), (v, cell[j][1])
        todo += [(above, use), (below, use)]
    return out, None


def _cut(side: _Side, rough: _Side, cell, fcell, rows, sums, H):
    """Where to cut a cell that no test alone proves: ``(input, value)``."""
    best, share = None, PEEL_SHARE
    ends = None
    h = float(H)
    for i, row in rows.items():
        endless = [j for j, c in enumerate(row) if c == INF]
        if len(endless) < 2:
            total = rough.tests[i][1] + sum(c for c in row if c != INF)
            for j in endless or range(len(cell)):
                p, q = fcell[j]
                if q <= p:
                    continue
                part = rough.level(i, j, h - total + (0 if endless else row[j]))
                if part is None:
                    continue
                u, v = max(part[0], p), min(part[1], q)
                if v > u and (v - u) / (q - p) > share:
                    share, best = (v - u) / (q - p), (i, j)
        # a slope without limit: the cell must be cut at the test itself
        for j in endless:
            (p, q), (lo, hi) = cell[j], side.tests[i][0][j]
            for v, blocked in ((lo, side.slopes[j][1] == INF), (hi, side.slopes[j][0] == -INF)):
                if blocked and p < v < q and (ends is None or len(endless) < ends[0]):
                    ends = len(endless), j, v
    if best is not None:
        i, j = best
        p, q = cell[j]
        exact = side.costs(i, cell)
        part = side.level(i, j, H - side.tests[i][1] - sum(c for k, c in enumerate(exact) if k != j))
        if part is not None:
            v, up = (part[0], True) if part[0] > p else (part[1], False)
            if p < v < q:
                w = _tidy(v, q - p, up)
                return j, w if p < w < q else v
    if ends is not None:
        return ends[1], ends[2]
    i = min(rows, key=sums.__getitem__)
    wide = [j for j, (p, q) in enumerate(fcell) if q > p] or \
        [j for j, (p, q) in enumerate(cell) if q > p]
    j = max(wide, key=lambda j: rough.spread(i, j, fcell))
    return j, (cell[j][0] + cell[j][1]) / 2


def _worst(slopes, tests, dom):
    """The point of the domain where the bound is highest, nearly; the bound there; and a number that
    the bound nowhere exceeds."""
    exact = _Side(slopes, tests)
    face, fixed = list(dom), False
    for j, (a, b) in enumerate(slopes):
        p, q = dom[j]
        if q > p and (b == INF or a == -INF):
            face[j], fixed = ((q, q) if b == INF else (p, p)), True
    if fixed and exact.at([(p + q) / 2 for p, q in face]) == INF:
        return [(p + q) / 2 for p, q in face], INF, INF
    side = _Side(slopes, tests, float)
    top = [(float(p), float(q)) for p, q in dom]
    best, where = -INF, None

    def look(cell):
        nonlocal best, where
        rows = [side.costs(i, cell) for i in range(len(side.tests))]
        sums = [side.tests[i][1] + sum(r) for i, r in enumerate(rows)]
        i = min(range(len(sums)), key=sums.__getitem__)
        for x in side.look(i, cell):
            v = side.at(x)
            if v > best and v != INF:
                best, where = v, x
        wide = [j for j, (p, q) in enumerate(cell) if q > p]
        j = max(wide, key=lambda j: side.spread(i, j, cell)) if wide else None
        cut = None
        if j is not None:
            p, q = cell[j]
            kinks = [v for s in range(len(sums)) for v in side.tests[s][0][j] if p < v < q]
            cut = kinks[0] if rows[i][j] == INF and kinks else (p + q) / 2
        return sums[i], j, cut
    heap, count = [], itertools.count()
    bound, j, cut = look(top)
    heapq.heappush(heap, (-bound, next(count), top, j, cut))
    first = bound
    while heap and next(count) < WORST_CELLS:
        up, _, cell, j, cut = heap[0]
        spread = max((first if first != INF else -up) - min(h for _, h in side.tests), 1e-300)
        if -up != INF and -up - best <= WORST_GAP * spread or j is None:
            break
        heapq.heappop(heap)
        for part in ((cell[j][0], cut), (cut, cell[j][1])):
            c = list(cell)
            c[j] = part
            b, k, v = look(c)
            heapq.heappush(heap, (-b, next(count), c, k, v))
    point = []
    for v, (p, q) in zip(where, dom):
        w = Fraction(repr(float(f"{v:.4g}")))
        point.append(min(max(w, p), q))
    # a plainer point, where one is nearly as bad: an end of the domain, or fewer digits
    value = exact.at(point)
    floor = value - TIDY_SHARE * (value - min(h for _, h in tests))
    for j, (p, q) in enumerate(dom):
        short = Fraction(repr(float(f"{float(point[j]):.2g}")))
        for v in sorted((p, q), key=lambda e: abs(e - point[j])) + [short]:
            other = point[:j] + [v] + point[j + 1:]
            if p <= v <= q and exact.at(other) >= floor:
                point = other
                break
    return point, exact.at(point), -heap[0][0]


# --- reading ---------------------------------------------------------------------------------

class _Problem:
    """The inputs, tests and claim of a certificate, with the slopes along inputs or groups."""

    def __init__(self, inputs, tests, groups=None, model=False):
        if not inputs or not tests:
            raise ValueError("give at least one input and one test")
        self.inputs, self.model = [dict(i) for i in inputs], model
        self.box = [(_q(i["low"]), _q(i["high"])) for i in inputs]
        self.tests = []
        for t in tests:
            at = [_q(v) for v in t["at"]]
            if len(at) != len(inputs):
                raise ValueError(f"a test with {len(at)} inputs instead of {len(inputs)}")
            lo, hi = ([_q(v) for v in t.get(k, t["at"])] for k in ("from", "to"))
            m, u = _q(t["measured"]), _q(t["uncertainty"])
            if model:
                if "predicted" not in t:
                    raise ValueError("max_error needs the predicted value of each test")
                m = _q(t["predicted"]) - m
                u += _q(t.get("predictedUncertainty", 0))
            self.tests.append((at, list(zip(lo, hi)), m - u, m + u))
        self.raw = [dict(t) for t in tests]
        self.groups = None if groups is None else [dict(g) for g in groups]
        slopes = self.inputs if groups is None else self.groups
        self.names = [s["name"] for s in slopes]
        self.slopes = [(_q(s["minSlope"]) if s.get("minSlope") is not None else -INF,
                        _q(s["maxSlope"]) if s.get("maxSlope") is not None else INF)
                       for s in slopes]
        for nm, (a, b) in zip(self.names, self.slopes):
            if a > b:
                raise ValueError(f"{nm}: maxSlope is below minSlope")
        self.points, self.ranges, self.dom = [t[0] for t in self.tests], [t[1] for t in self.tests], \
            self.box
        if groups is not None:
            U = _Units()
            sizes = []
            for i in self.inputs:
                (q, e), _ = U.parse(i["units"])
                if e != 0:
                    raise ValueError(f"{i['name']}: the size of {i['units']} involves π")
                sizes.append(q)
            index = [i["name"] for i in self.inputs]
            self.exps = [[int(g["exponents"].get(nm, 0)) for nm in index] for g in self.groups]
            self.scale = [math.prod((s ** e for s, e in zip(sizes, ex)), start=Fraction(1))
                          for ex in self.exps]
            if any(r[0] <= 0 for X in [self.box] + self.ranges for r in X):
                raise ValueError("with groups, the inputs must be positive")
            self.points = [self.values(x) for x in self.points]
            self.ranges = [self.group_box(X) for X in self.ranges]
            self.dom = self.group_box(self.box)

    def values(self, x):
        """The groups of the inputs ``x``."""
        return [k * math.prod((v ** e for v, e in zip(x, ex)), start=Fraction(1))
                for k, ex in zip(self.scale, self.exps)]

    def group_box(self, X):
        ends = [[tuple(r) if e >= 0 else (r[1], r[0]) for r, e in zip(X, ex)] for ex in self.exps]
        return [(self.values([r[0] for r in E])[i], self.values([r[1] for r in E])[i])
                for i, E in enumerate(ends)]

    def side(self, sign, exact_inputs=False):
        """The upper side of the claim (``sign`` 1), or the lower one seen for ``-f`` (-1)."""
        boxes = [[(v, v) for v in x] for x in self.points] if exact_inputs else self.ranges
        s = self.slopes if sign > 0 else _neg(self.slopes)
        return s, [(X, t[3] if sign > 0 else -t[2]) for X, t in zip(boxes, self.tests)]

    def disagree(self):
        """A pair of tests that contradicts the slopes at the inputs as set, or ``None``."""
        for i, k in itertools.product(range(len(self.tests)), repeat=2):
            if self.short(i, k, self.points[i], self.points[k]) > 0:
                return i, k
        return None

    def short(self, i, k, x, y):
        """By how much test ``k`` at ``y`` is too high for test ``i`` at ``x``."""
        c = sum(_rise(s, b - a) for s, a, b in zip(self.slopes, x, y))
        return self.tests[k][2] - self.tests[i][3] - c

    def settle(self):
        """Without groups, move the inputs as set inside their boxes until the tests agree."""
        for _ in range(20 * len(self.tests) ** 2):
            pair = self.disagree()
            if pair is None:
                return None
            i, k = pair
            if self.groups is not None or i == k:
                return pair
            ends = [max(((a, b) for a in r for b in t), key=lambda ab: _rise(s, ab[1] - ab[0]))
                    for s, r, t in zip(self.slopes, self.ranges[i], self.ranges[k])]
            x, y = self.points[i], self.points[k]
            for share in (Fraction(1, 4), Fraction(1, 2), Fraction(3, 4), Fraction(1)):
                x2 = [a + share * (e[0] - a) for a, e in zip(x, ends)]
                y2 = [a + share * (e[1] - a) for a, e in zip(y, ends)]
                if self.short(i, k, x2, y2) <= 0:
                    break
            else:
                return pair
            self.points[i], self.points[k] = x2, y2
        return self.disagree()

    def check_agreement(self):
        pair = self.settle()
        if pair is not None:
            i, k = pair
            name = [t.get("name", f"test {j}") for j, t in enumerate(self.raw)]
            far = self.short(i, k, self.points[i], self.points[k])
            raise FewTestsContradiction(
                f"the assumed slopes cannot be right with both {name[i]} and {name[k]}: from the "
                f"first to the second the {'error' if self.model else 'quantity'} rises by at least "
                f"{float(far):.6g} more than they allow. Allow steeper slopes, or look for a fault "
                "in a test", pair)

    def inputs_for(self, point):
        """Inputs of the domain whose groups are nearly ``point`` (``None`` if none is found)."""
        logs = [[math.log(a), math.log(b)] for a, b in self.box]
        y = [(a + b) / 2 for a, b in logs]
        want = [math.log(float(p / k)) for p, k in zip(point, self.scale)]
        for _ in range(4000):
            for ex, w in zip(self.exps, want):
                miss = w - sum(e * v for e, v in zip(ex, y))
                n = sum(e * e for e in ex)
                y = [v + miss * e / n for v, e in zip(y, ex)]
            y = [min(max(v, a), b) for v, (a, b) in zip(y, logs)]
        if max(abs(w - sum(e * v for e, v in zip(ex, y))) for ex, w in zip(self.exps, want)) > 1e-3:
            return None
        return [float(f"{math.exp(v):.4g}") for v in y]


def _limits(low, high, max_error):
    if max_error is not None:
        if low is not None or high is not None:
            raise ValueError("give max_error, or low and high, not both")
        E = _q(max_error)
        if E < 0:
            raise ValueError("max_error must be at least 0")
        return -E, E
    if low is None and high is None:
        raise ValueError("give low, high or max_error")
    return tuple(None if v is None else _q(v) for v in (low, high))


def _sides(low, high):
    """The sides of a claim: name, sign and limit of ``sign * f``."""
    return ([] if high is None else [("high", 1, high)]) + \
        ([] if low is None else [("low", -1, -low)])


def _text(P, x):
    return ", ".join(f"{nm} = {float(v):.6g}" for nm, v in zip(P.names, x))


def _not_shown(P: _Problem, sides, hole, hole_side):
    """The exception for a claim that the tests do not show: the worst point of the worse side, or
    ``hole``, a point of ``hole_side`` where the claim is not shown, if it is worse."""
    found = []
    for name, sign, H in sides:
        s, t = P.side(sign)
        _no_end(P, s)
        x, v, _ = _worst(s, t, P.dom)
        if name == hole_side and _Side(s, t).at(hole) > v:
            x, v = hole, _Side(s, t).at(hole)
        found.append((v - H, name, sign, H, x, v))
    gap, name, sign, H, x, v = max(found, key=lambda f: f[0])
    s, t = P.side(sign, exact_inputs=True)
    breaks = True if _Side(s, t).at(x) > H else None
    inputs = P.inputs_for(x) if P.groups is not None else None
    if P.groups is not None and inputs is None:
        breaks = None
    what = "error of the model" if P.model else "quantity"
    word = "at most" if sign > 0 else "at least"
    says = "nothing" if v == INF else f"only {word} {float(sign * v):.6g}"
    why = ("A function with the assumed slopes agrees with all the tests and breaks the claim there"
           if breaks else "Whether a quantity that agrees with the tests can break the claim there is "
           "not known" + (": no inputs of the domain with these groups were found" if
                          P.groups is not None and inputs is None else
                          ", since the inputs of the tests are uncertain"))
    where = _text(P, x) + ("" if inputs is None else " (for example " + ", ".join(
        f"{i['name']} = {q:.6g}" for i, q in zip(P.inputs, inputs)) + ")")
    beyond = [nm for nm, (a, b), t in zip(P.names, s, range(len(s))) if (a == -INF or b == INF) and
              any(r[t][0] < r[t][1] for r in P.ranges)] if v == INF else []
    more = "" if not beyond else (f". With uncertain inputs, set {', '.join(beyond)} beyond the end "
                                  "of the domain by the uncertainty, so that the test covers it")
    return FewTestsNotShown(
        f"the tests do not show the claim: at {where} they say {says} for the {what}, and the claim "
        f"is {word} {float(sign * H):.6g}. {why}. The most useful next test is there{more}",
        [float(q) if P.groups is not None else q for q in x], INF if v == INF else sign * v, name,
        breaks, inputs)


def _no_end(P, slopes):
    for nm, (a, b), (p, q) in zip(P.names, slopes, P.dom):
        if a == -INF and b == INF and q > p:
            raise ValueError(f"{nm}: no slope is limited, so no number of tests says anything "
                             "between them: assume a trend or a greatest slope")


# --- the public functions ----------------------------------------------------------------------

def few_tests_certificate(inputs: Sequence[dict], tests: Sequence[dict], *, low=None, high=None,
                          max_error=None, groups: Sequence[dict] | None = None,
                          quantity: str | None = None, units: str | None = None,
                          max_cells: int = 20000) -> dict:
    """A ``few-tests-validation`` certificate: ``low <= f <= high`` on the whole domain (either may be
    left out), or, with ``max_error``, ``|predicted - real| <= max_error``.

    ``inputs``: ``{"name", "units", "low", "high", "minSlope", "maxSlope"}`` each (a slope left out
    has no limit); ``tests``: ``{"at", "measured", "uncertainty"}``, with ``"predicted"`` for a model,
    and ``"from"``, ``"to"`` when the inputs are uncertain. ``groups``: dimensionless groups
    ``{"name", "exponents", "minSlope", "maxSlope"}``, which then hold the slopes.

    Raises ``FewTestsNotShown`` with the most useful next test, ``FewTestsContradiction`` when the
    tests contradict the slopes, and ``ValueError`` when more than ``max_cells`` cells are needed
    (the claim is then too close to what the tests show)."""
    P = _Problem(inputs, tests, groups, max_error is not None)
    lo, hi = _limits(low, high, max_error)
    P.check_agreement()
    proofs = {}
    for name, sign, H in _sides(lo, hi):
        try:
            cells, hole = _cover(_Side(*P.side(sign)), P.dom, H, max_cells)
        except _TooMany:
            raise ValueError(f"no proof with {max_cells} cells for the {name} bound: allow more cells "
                             "(max_cells), a little more room in the claim, or make another test") \
                from None
        if cells is None:
            raise _not_shown(P, _sides(lo, hi), hole, name)
        proofs[f"{name}Proof"] = [c if isinstance(c, int) else [c[0], fraction_text(c[1])]
                                  for c in cells]

    def plain(d, keys):
        return {k: fraction_text(_q(v)) if k in keys else v for k, v in d.items() if v is not None}
    cert = {"kind": "few-tests-validation",
            "inputs": [plain(i, ("low", "high", "minSlope", "maxSlope")) for i in P.inputs]}
    if P.groups is not None:
        cert["groups"] = [plain(g, ("minSlope", "maxSlope")) for g in P.groups]
    cert["tests"] = []
    for i, t in enumerate(P.raw):
        t = plain(t, ("measured", "uncertainty", "predicted", "predictedUncertainty"))
        for k in ("at", "from", "to"):
            if k in t:
                x = P.points[i] if k == "at" and P.groups is None else t[k]
                t[k] = [fraction_text(_q(v)) for v in x]
        cert["tests"].append(t)
    for k, v in (("low", low), ("high", high), ("maxError", max_error)):
        if v is not None:
            cert[k] = fraction_text(_q(v))
    cert.update(proofs)
    for k, v in (("quantity", quantity), ("units", units)):
        if v is not None:
            cert[k] = v
    return cert


def few_tests_bounds(inputs, tests, *, groups=None, model=False) -> tuple[float, float]:
    """The best bounds ``(low, high)`` that the tests show on the whole domain, rounded outwards by
    about a thousandth of their spread (infinite when there is none). With ``model``, the bounds of
    the error of the model, predicted less real."""
    P = _Problem(inputs, tests, groups, model)
    P.check_agreement()
    out = []
    for sign in (-1, 1):
        s, t = P.side(sign)
        _no_end(P, s)
        _, v, top = _worst(s, t, P.dom)
        if top == INF:
            out.append(sign * INF)
            continue
        size = max(abs(top), abs(float(v)))
        step = 10.0 ** (math.floor(math.log10(size)) - 3) if size > 0 else 1.0
        out.append(sign * float(f"{math.ceil(top / step + 1e-9) * step:.12g}"))
    return out[0], out[1]


def few_tests_range(inputs, tests, x, *, groups=None, model=False):
    """The least and the greatest value that the tests and the slopes allow at the inputs ``x``, as
    exact fractions (or infinite). When the inputs of the tests are exact, every value between is
    possible."""
    P = _Problem(inputs, tests, groups, model)
    P.check_agreement()
    x = [_q(v) for v in x]
    if groups is not None:
        x = P.values(x)
    return -_Side(*P.side(-1)).at(x), _Side(*P.side(1)).at(x)


# --- plans -------------------------------------------------------------------------------------

def _spot(s, p, q):
    """The best place in ``[p, q]`` for a test, and what the slopes cost there."""
    a, b = s
    if b <= 0 and a >= 0:
        return (p + q) / 2, Fraction(0)
    if b <= 0:
        return p, Fraction(0)
    if a >= 0:
        return q, Fraction(0)
    if b == INF and a == -INF:
        return (p + q) / 2, INF if q > p else Fraction(0)
    if b == INF:
        return q, -a * (q - p)
    if a == -INF:
        return p, b * (q - p)
    return q - (q - p) * -a / (b - a), (q - p) * b * -a / (b - a)


def _middle(slopes):
    """Slopes whose best place is the middle and that serve both sides of a claim."""
    out = []
    for a, b in slopes:
        L = max(abs(a), abs(b))
        out.append((-L, L))
    return out


def _grid(costs, room):
    """Numbers of parts per input, of small product, with ``sum(cost / parts) <= room``."""
    active = [j for j, c in enumerate(costs) if c > 0]
    if any(costs[j] == INF for j in active) or (active and room <= 0) or room < 0:
        return None
    n = [1] * len(costs)
    if not active:
        return n
    guess = [math.ceil(len(active) * costs[j] / room) for j in active]
    best = math.prod(guess), guess
    if len(active) > 1:
        tries = [sorted({max(1, g + d) for d in (-3, -2, -1, 0, 1, 2, 3)}) for g in guess[:-1]]
        for parts in itertools.islice(itertools.product(*tries), 200000):
            rest = room - sum(costs[j] / m for j, m in zip(active, parts))
            if rest > 0:
                m = math.ceil(costs[active[-1]] / rest)
                best = min(best, (math.prod(parts) * m, [*parts, m]))
    for j, m in zip(active, best[1]):
        n[j] = m
    return n


def _grid_points(slopes, dom, n):
    parts = [[_spot(s, p + (q - p) * i / m, p + (q - p) * (i + 1) / m)[0] for i in range(m)]
             for s, (p, q), m in zip(slopes, dom, n)]
    return [list(x) for x in itertools.product(*parts)]


def _fewest(slopes, dom, room):
    """No tests fewer than this can do: the volume of what one test covers. ``None``: no number."""
    # one test covers, in the inputs that cost both ways, at most the points h with
    # sum(cost of h) <= room, plus what the other inputs may give back
    both = [(a, b, q - p) for (a, b), (p, q) in zip(slopes, dom) if a < 0 < b and q > p]
    for (a, b), (p, q) in zip(slopes, dom):
        room += max(a, -b, 0) * (q - p) if a >= 0 or b <= 0 else 0
    if room < 0 or any(a == -INF and b == INF for a, b, _ in both):
        return None
    if not both:
        return 1
    if room == 0:
        return None
    volume = room ** len(both) / math.factorial(len(both))
    for a, b, w in both:
        volume *= (Fraction(1) / b if b != INF else 0) + (Fraction(1) / -a if a != -INF else 0)
        volume /= w
    return max(1, math.ceil(1 / volume))


def _adaptive(slopes, dom, limit, room):
    """Points for a prediction that varies: cells cut until the test planned in each suffices;
    ``None`` when they are more than ``limit``."""
    points, todo = [], [list(dom)]
    while todo:
        cell = todo.pop()
        spots = [_spot(s, p, q) for s, (p, q) in zip(slopes, cell)]
        x = [v for v, _ in spots]
        r = room(x)
        if r < 0:
            raise ValueError("the claim fails at "
                             f"{[float(v) for v in x]} if the test gives what is predicted")
        if sum(c for _, c in spots) <= r:
            points.append(x)
            continue
        if len(points) + len(todo) >= limit:
            return None
        j = max(range(len(cell)), key=lambda j: spots[j][1])
        p, q = cell[j]
        for part in ((p, (p + q) / 2), ((p + q) / 2, q)):
            c = list(cell)
            c[j] = part
            todo.append(c)
    return points


def few_tests_plan(inputs: Sequence[dict], *, low=None, high=None, max_error=None, uncertainty=0,
                   predicted: Callable | float | None = None, limit: int = 200) -> FewTestsPlan:
    """Where to test, before any test: points that suffice for the claim if every test gives what is
    ``predicted``, within ``uncertainty`` (the sum of both uncertainties, for a model).

    ``predicted`` is a number or a function of the list of inputs; for ``max_error`` it is the error
    expected, 0 by default. The plan is small, not always the smallest: ``at_least`` says how many
    tests any plan needs. When more than ``limit`` tests are needed, ``points`` is ``None``, and
    ``count`` is their number (for a function ``predicted``, only a number they exceed). Real results
    differ from the predictions, so make the tests one by one, and ask ``few_tests_certificate`` after
    each one what is still missing."""
    lo, hi = _limits(low, high, max_error)
    if predicted is None:
        if max_error is None:
            raise ValueError("predicted: what the quantity is expected to be")
        predicted = 0
    u = _q(uncertainty)
    fn = predicted if callable(predicted) else None
    dom = [(_q(i["low"]), _q(i["high"])) for i in inputs]
    slopes = [(_q(i["minSlope"]) if i.get("minSlope") is not None else -INF,
               _q(i["maxSlope"]) if i.get("maxSlope") is not None else INF) for i in inputs]
    for i, (a, b), (p, q) in zip(inputs, slopes, dom):
        if a == -INF and b == INF and q > p:
            raise ValueError(f"{i['name']}: no slope is limited, so no number of tests suffices")
    sides = [(s if sign > 0 else _neg(s), sign, H) for _, sign, H in _sides(lo, hi)
             for s in (slopes,)]

    def value(x):
        v = fn([float(c) for c in x])
        return v if isinstance(v, Fraction) else read_fraction(float(v))
    fewest, plans = 1, []
    if fn is None:
        rooms = [H - u - sign * _q(predicted) for _, sign, H in sides]
        if min(rooms) < 0:
            raise ValueError("the claim fails if a test gives what is predicted, within its "
                             "uncertainty")
        bounds = [_fewest(s, dom, r) for (s, _, _), r in zip(sides, rooms)]
        if None in bounds:
            raise ValueError("no number of tests suffices: the uncertainty leaves no room for the "
                             "slopes")
        fewest = max(bounds)
        grids = [_grid([_spot(s, p, q)[1] for s, (p, q) in zip(s_, dom)], r)
                 for (s_, _, _), r in zip(sides, rooms)]
        plans.append([(s, n) for (s, _, _), n in zip(sides, grids)])
        both = _middle(slopes)
        if len(sides) == 2 and all(b != INF for _, b in both):
            n = _grid([_spot(s, p, q)[1] for s, (p, q) in zip(both, dom)], min(rooms))
            if n is not None:
                plans.insert(0, [(both, n)])
        plan = min(plans, key=lambda pl: sum(math.prod(n) for _, n in pl))
        count = sum(math.prod(n) for _, n in plan)
        if count > limit:
            return FewTestsPlan(count, None, fewest)
        found = [x for s, n in plan for x in _grid_points(s, dom, n)]
    else:
        found = []
        for s, sign, H in sides:
            part = _adaptive(s, dom, limit, lambda x: H - u - sign * value(x))
            if part is None:
                return FewTestsPlan(limit, None, fewest)
            found += part
    points = [list(x) for x in dict.fromkeys(map(tuple, found))]
    points = _prune(points, sides, dom, u, value if fn else lambda x: _q(predicted))
    return FewTestsPlan(len(points), points, fewest)


#: Plans of at most this many points are tried without each point in turn, with proofs of at most this
#: many cells.
PRUNE_POINTS, PRUNE_CELLS = 40, 300


def _prune(points, sides, dom, u, value):
    """Leave out the points that the others make unnecessary."""
    if len(points) > PRUNE_POINTS:
        return points
    values = [value(x) for x in points]

    def enough(keep):
        for s, sign, H in sides:
            tests = [([(v, v) for v in points[i]], sign * values[i] + u) for i in keep]
            try:
                if _cover(_Side(s, tests), dom, H, PRUNE_CELLS)[0] is None:
                    return False
            except _TooMany:
                return False
        return True
    keep = list(range(len(points)))
    for i in range(len(points)):
        rest = [k for k in keep if k != i]
        if rest and enough(rest):
            keep = rest
    return [points[i] for i in keep]
