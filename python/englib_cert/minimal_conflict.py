"""Producer of ``minimal-conflict`` certificates: smallest sets of linear limits that cannot all
hold, and the limits to drop so that the others do."""

from __future__ import annotations

from fractions import Fraction

from ._common import fraction_text
from .linear_range import _plain, _simplex, _Unbounded

__all__ = ["minimal_conflict_certificate"]


def _solve(n, table, keep):
    """``(point, None)`` if the rows ``keep`` can all hold, else ``(None, multipliers)``."""
    columns, costs, owner = [], [], []
    for r in keep:
        terms, low, high = table[r]
        for limit, s in ((low, 1), (high, -1)):
            if limit is not None:
                columns.append({j: s * q for j, q in terms.items()})
                costs.append(_plain(-s * limit))
                owner.append((r, s))
    try:
        solved = _simplex(n, columns, costs, [0] * n)
    except _Unbounded as ray:
        multipliers: dict[int, Fraction] = {}
        for k, value in ray.columns.items():
            r, s = owner[k]
            multipliers[r] = multipliers.get(r, 0) + s * value
        return None, {r: y for r, y in multipliers.items() if y}
    return [-p for p in solved[1]], None


def _sparse(point):
    return [[j, fraction_text(v)] for j, v in enumerate(point) if v]


def _smallest(n, table, multipliers, prefer):
    """A conflict from which no row can be removed, with a point without each row. The rows in
    ``prefer`` are tried for removal last, so that they stay when there is a choice."""
    while True:
        rows = sorted(multipliers, key=lambda r: (r in prefer, r))
        points = {}
        for r in rows:
            point, smaller = _solve(n, table, [q for q in rows if q != r])
            if point is None:
                multipliers = smaller
                break
            points[r] = point
        else:
            return multipliers, points


def minimal_conflict_certificate(*, unknowns, rows, assumptions=()) -> dict:
    """A ``minimal-conflict`` certificate.

    ``unknowns`` and ``rows`` as for ``linear_range_certificate``; ``assumptions``: the names of
    the rows that are hypotheses (a square corner, equal thicknesses) and not measures. The
    certificate gives smallest conflicting sets until dropping one row of each leaves rows that
    can all hold. For the repair, an assumption is set aside before a measure, then the limit
    found in the most conflicts, and what turns out not to be needed is put back: it is a set
    without which the rest agree, not a proof that these are the wrong ones.

    Raises ``ValueError`` if all the rows can hold."""
    unknowns = list(unknowns)
    place = {u: j for j, u in enumerate(unknowns)}
    n = len(unknowns)
    names = [name for name, *_ in rows]
    table = []
    for _, terms, low, high in rows:
        table.append(({place[u]: _plain(Fraction(str(q))) for u, q in terms.items() if q},
                      None if low is None else Fraction(str(low)),
                      None if high is None else Fraction(str(high))))
    supposed = {names.index(a) for a in assumptions}
    keep = list(range(len(table)))
    conflicts, dropped = [], []
    seen: dict[int, int] = {}
    while True:
        point, multipliers = _solve(n, table, keep)
        if point is not None:
            break
        multipliers, points = _smallest(n, table, multipliers, supposed)
        conflicts.append({
            "using": [[r, fraction_text(y)] for r, y in sorted(multipliers.items())],
            "without": [{"row": r, "point": _sparse(points[r])} for r in sorted(points)]})
        for r in multipliers:
            seen[r] = seen.get(r, 0) + 1
        # drop an assumption if there is one, else the limit found in the most conflicts
        drop = max(multipliers, key=lambda r: (r in supposed, seen[r], r))
        dropped.append(drop)
        keep.remove(drop)
    for r in list(reversed(dropped)):           # put back what does not need to be dropped
        again = _solve(n, table, keep + [r])[0]
        if again is not None:
            keep.append(r)
            dropped.remove(r)
            point = again
    if not conflicts:
        raise ValueError("no conflict: all the limits can hold together")
    out_rows = []
    for name, (terms, low, high) in zip(names, table):
        row = {"name": name, "terms": [[j, fraction_text(q)] for j, q in terms.items()]}
        if low is not None:
            row["low"] = fraction_text(low)
        if high is not None:
            row["high"] = fraction_text(high)
        out_rows.append(row)
    cert = {"kind": "minimal-conflict", "unknowns": unknowns, "rows": out_rows,
            "conflicts": conflicts,
            "repair": {"dropped": [names[r] for r in dropped], "point": _sparse(point)}}
    if supposed:
        cert["assumptions"] = [names[r] for r in sorted(supposed)]
    return cert
