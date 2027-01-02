"""Producer of ``linear-range`` certificates: the ranges that linear limits force on expressions
of free unknowns, with the multipliers that prove them.

The linear programs are solved here by a simplex method in exact fractions, meant for up to a few
hundred unknowns and rows. The checker verifies the result, whatever found it."""

from __future__ import annotations

from fractions import Fraction

from ._common import fraction_text

#: After this many pivots without progress, the simplex method takes the first column and row that
#: qualify (Bland's rule), which cannot cycle.
_STALL = 50

__all__ = ["linear_range_certificate"]


def _plain(q):
    """A whole number as an ``int``, which is much faster than a ``Fraction``."""
    return q.numerator if q.denominator == 1 else q


def _divide(a, b):
    return _plain(Fraction(a) / b) if a % b else a // b


class _Unbounded(Exception):
    """The dual program grows without limit along ``columns`` (column to size): the limits
    conflict."""

    def __init__(self, columns):
        super().__init__(columns)
        self.columns = columns


def _simplex(n, columns, costs, rhs):
    """Minimise ``costs · z`` over ``z >= 0`` with ``Σ z_k columns[k] = rhs`` (``n`` equations,
    each column a dictionary). Returns ``(z, prices)``, or ``None`` if no ``z`` fits."""
    sign = [-1 if b < 0 else 1 for b in rhs]
    columns = [{i: _plain(sign[i] * v) for i, v in c.items()} for c in columns]
    count = len(columns)
    inverse = [{i: 1} for i in range(n)]                    # rows of the inverse of the basis
    values = [_plain(abs(b)) for b in rhs]
    basis = [count + i for i in range(n)]                   # the artificial columns

    def prices(cost):
        out = {}
        for r, k in enumerate(basis):
            c = cost(k)
            if c:
                for i, v in inverse[r].items():
                    out[i] = out.get(i, 0) + c * v
        return out

    def pivot(entering, direction, leaving):
        d = direction[leaving]
        row = {i: _divide(v, d) for i, v in inverse[leaving].items()}
        value = _divide(values[leaving], d)
        for r, f in direction.items():
            if r != leaving:
                target = inverse[r]
                for i, v in row.items():
                    new = target.get(i, 0) - f * v
                    if new:
                        target[i] = new
                    else:
                        target.pop(i, None)
                values[r] -= f * value
        inverse[leaving], values[leaving], basis[leaving] = row, value, entering

    def run(cost, phase):
        stall = 0
        pi = prices(cost)
        while True:
            basic = set(basis)
            entering, best = None, 0
            for k in range(count):
                if k in basic:
                    continue
                reduced = cost(k) - sum(pi.get(i, 0) * v for i, v in columns[k].items())
                if reduced < best:
                    entering, best = k, reduced
                    if stall > _STALL:
                        break
            if entering is None:
                return pi
            column = list(columns[entering].items())
            direction = {}
            for r in range(n):
                row = inverse[r]
                d = 0
                for i, v in column:
                    if i in row:
                        d += v * row[i]
                if d:
                    direction[r] = d
            ratios = [(_divide(values[r], d) if d > 0 else 0, basis[r], r)
                      for r, d in direction.items()
                      if d > 0 or (phase == 2 and basis[r] >= count)]
            if not ratios:
                ray = {entering: Fraction(1)}
                ray.update({basis[r]: -d for r, d in direction.items() if basis[r] < count})
                raise _Unbounded({k: v for k, v in ray.items() if v})
            ratio, _, leaving = min(ratios)
            stall = stall + 1 if ratio == 0 else 0
            pivot(entering, direction, leaving)
            for i, v in inverse[leaving].items():           # the prices after the pivot
                pi[i] = pi.get(i, 0) + best * v

    run(lambda k: 1 if k >= count else 0, 1)
    if any(values[r] for r, k in enumerate(basis) if k >= count):
        return None
    pi = run(lambda k: costs[k] if k < count else 0, 2)
    z = {k: values[r] for r, k in enumerate(basis) if k < count and values[r]}
    return z, [sign[i] * pi.get(i, Fraction(0)) for i in range(n)]


def _lowest(n, rows, target, without, names):
    """The least value of ``target`` under ``rows`` other than ``without``: ``(bound,
    multipliers, point)``, or ``None`` when nothing limits it."""
    columns, costs, owner = [], [], []
    for r, (terms, low, high) in enumerate(rows):
        if r == without:
            continue
        for limit, s in ((low, 1), (high, -1)):
            if limit is not None:
                columns.append({j: s * q for j, q in terms.items()})
                costs.append(-s * limit)
                owner.append((r, s))
    rhs = [target.get(j, 0) for j in range(n)]
    costs = [_plain(c) for c in costs]
    try:
        solved = _simplex(n, columns, costs, rhs)
    except _Unbounded as conflict:
        involved = sorted({owner[k][0] for k in conflict.columns})
        raise ValueError("these limits cannot all hold: "
                         + ", ".join(names[r] for r in involved)) from None
    if solved is None:
        return None
    z, prices = solved
    multipliers: dict[int, Fraction] = {}
    for k, value in z.items():
        r, s = owner[k]
        multipliers[r] = multipliers.get(r, 0) + s * value
    bound = -sum(costs[k] * value for k, value in z.items())
    return bound, {r: y for r, y in multipliers.items() if y}, [-p for p in prices]


def _exact(value):
    return None if value is None else Fraction(str(value))


def linear_range_certificate(*, unknowns, rows, ranges) -> dict:
    """A ``linear-range`` certificate.

    ``unknowns``: their names. ``rows``: a list of ``(name, terms, low, high)``, with ``terms`` a
    dictionary from unknown to coefficient and ``low`` or ``high`` possibly ``None``.
    ``ranges``: for each, the name of a row (its range as the other rows force it, and so the
    smallest mistake in that measure that is certain to show) or a dictionary from unknown to
    coefficient (its range under all rows). Numbers are taken exactly.

    Raises ``ValueError`` naming the limits that conflict, or the expression that nothing
    limits."""
    unknowns = list(unknowns)
    place = {u: j for j, u in enumerate(unknowns)}
    n = len(unknowns)

    def indexed(terms):
        return {place[u]: Fraction(str(q)) for u, q in terms.items() if q}

    names = [name for name, *_ in rows]
    table = [(indexed(terms), _exact(low), _exact(high)) for _, terms, low, high in rows]
    row_of = {name: r for r, name in enumerate(names)}
    point = None
    claims = []
    for wanted in ranges:
        if isinstance(wanted, str):
            without = row_of[wanted]
            target, claim = table[without][0], {"row": wanted}
        else:
            without = None
            target = indexed(wanted)
            claim = {"of": [[j, fraction_text(q)] for j, q in target.items()]}
        for side, source, sign in (("low", "lowFrom", 1), ("high", "highFrom", -1)):
            found = _lowest(n, table, {j: sign * q for j, q in target.items()}, without, names)
            if found is None:
                continue
            bound, multipliers, x = found
            claim[side] = fraction_text(sign * bound)
            claim[source] = [[r, fraction_text(sign * y)] for r, y in sorted(multipliers.items())]
            if without is None:
                point = x
        if "low" not in claim and "high" not in claim:
            raise ValueError(f"nothing limits {wanted!r}: add a measure that involves it")
        claims.append(claim)
    if point is None:
        point = _lowest(n, table, {}, None, names)[2]
    out_rows = []
    for name, (terms, low, high) in zip(names, table):
        row = {"name": name, "terms": [[j, fraction_text(q)] for j, q in terms.items()]}
        if low is not None:
            row["low"] = fraction_text(low)
        if high is not None:
            row["high"] = fraction_text(high)
        out_rows.append(row)
    return {"kind": "linear-range", "unknowns": unknowns, "rows": out_rows,
            "point": [fraction_text(v) for v in point], "ranges": claims}
