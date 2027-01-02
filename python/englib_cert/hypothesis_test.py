"""Producer of ``hypothesis-test`` certificates: whether measures reject a supposition about an
object (a square corner, a straight wall), and how wrong it could be without showing."""

from __future__ import annotations

from fractions import Fraction

from ._common import fraction_text
from .linear_range import _lowest, _plain, _simplex

__all__ = ["hypothesis_test_certificate"]


def _echelon(rows):
    """The rows in reduced echelon form, as ``{pivot: row}``."""
    basis: dict[int, dict] = {}
    for row in rows:
        rest = _reduce(basis, row)
        if not rest:
            continue
        pivot = min(rest)
        rest = {j: Fraction(v) / rest[pivot] for j, v in rest.items()}
        for p, other in basis.items():
            if pivot in other:
                basis[p] = _subtract(other, rest, other[pivot])
        basis[pivot] = rest
    return basis


def _subtract(a, b, factor):
    out = dict(a)
    for j, v in b.items():
        out[j] = out.get(j, 0) - factor * v
        if not out[j]:
            del out[j]
    return out


def _reduce(basis, row):
    for j in [j for j in row if j in basis]:
        if j in row:
            row = _subtract(row, basis[j], row[j])
    return row


def _unseen(basis, target):
    """A direction that changes no row of ``basis`` and changes ``target``, or ``None``."""
    rest = _reduce(basis, target)
    if not rest:
        return None
    free = min(rest)
    direction = {p: -row[free] for p, row in basis.items() if free in row}
    direction[free] = Fraction(1)
    return direction


def _tightest(n, measures, target):
    """Multipliers of measures that add up to ``target`` with the least ``Σ |y| width``, or
    ``None`` if those with two limits cannot."""
    columns, costs, owner = [], [], []
    for r, (terms, low, high) in enumerate(measures):
        if low is None or high is None:
            continue
        for s in (1, -1):
            columns.append({j: s * q for j, q in terms.items()})
            costs.append(_plain(high - low))
            owner.append((r, s))
    solved = _simplex(n, columns, costs, [target.get(j, 0) for j in range(n)])
    if solved is None:
        return None
    multipliers: dict[int, Fraction] = {}
    for k, value in solved[0].items():
        r, s = owner[k]
        multipliers[r] = multipliers.get(r, 0) + s * value
    return {r: y for r, y in multipliers.items() if y}


def hypothesis_test_certificate(*, unknowns, rows, hypotheses) -> dict:
    """A ``hypothesis-test`` certificate.

    ``unknowns`` and ``rows`` as for ``linear_range_certificate``; ``hypotheses``: the names of
    the rows that are suppositions, each with the tolerance within which it counts as true. Every
    other row is a measure. Each hypothesis is rejected or found consistent, and comes with the
    departure from its tolerance above which a rejection is certain, or with the statement that
    no measure can show one.

    Raises ``ValueError`` if the measures contradict each other: find which with
    ``minimal_conflict_certificate``."""
    unknowns = list(unknowns)
    place = {u: j for j, u in enumerate(unknowns)}
    n = len(unknowns)
    names = [name for name, *_ in rows]
    table = []
    for _, terms, low, high in rows:
        table.append(({place[u]: _plain(Fraction(str(q))) for u, q in terms.items() if q},
                      None if low is None else Fraction(str(low)),
                      None if high is None else Fraction(str(high))))
    supposed = {names.index(h) for h in hypotheses}
    kept = [r for r in range(len(table)) if r not in supposed]
    measures = [table[r] for r in kept]
    measure_names = [names[r] for r in kept]
    basis = _echelon([terms for terms, _, _ in measures])

    def sparse(point):
        return [[j, fraction_text(v)] for j, v in enumerate(point) if v]

    def pairs(multipliers, sign=1):
        return [[kept[r], fraction_text(sign * y)] for r, y in sorted(multipliers.items())]

    agreed = sparse(_lowest(n, measures, {}, None, measure_names)[2])
    tests = []
    for name in hypotheses:
        terms, low, high = table[names.index(name)]
        test = {"hypothesis": name}
        below = _lowest(n, measures, terms, None, measure_names)
        above = _lowest(n, measures, {j: -q for j, q in terms.items()}, None, measure_names)
        if below is not None and high is not None and below[0] > high:
            test["rejected"] = {"using": pairs(below[1]), "point": agreed}
        elif above is not None and low is not None and -above[0] < low:
            test["rejected"] = {"using": pairs(above[1], -1), "point": agreed}
        else:
            both = measures + [(terms, low, high)]
            point = _lowest(n, both, {}, None, measure_names + [name])[2]
            test["consistent"] = {"point": sparse(point)}
        direction = _unseen(basis, terms)
        if direction is not None:
            test["blind"] = [[j, fraction_text(v)] for j, v in sorted(direction.items())]
        else:
            multipliers = _tightest(n, measures, terms)
            if multipliers is not None:
                test["detect"] = pairs(multipliers)
        tests.append(test)
    out_rows = []
    for name, (terms, low, high) in zip(names, table):
        row = {"name": name, "terms": [[j, fraction_text(q)] for j, q in terms.items()]}
        if low is not None:
            row["low"] = fraction_text(low)
        if high is not None:
            row["high"] = fraction_text(high)
        out_rows.append(row)
    return {"kind": "hypothesis-test", "unknowns": unknowns, "rows": out_rows,
            "hypotheses": list(hypotheses), "tests": tests}
