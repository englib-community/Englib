"""Producer of ``exceedance-probability`` certificates: how probable it is that a formula passes a
limit, when each input is only known as ranges with probabilities."""

from __future__ import annotations

import math
from fractions import Fraction
from itertools import product

from ._common import Formula, fraction_text
from .linear_range import _simplex

__all__ = ["exceedance_probability_certificate"]

#: How often the producer halves a range of a cell to show that the cell stays within the limits.
#: The checker does better with the same number, so the cells it finds open are among these.
_SPLIT = 4


def _out(lo, hi):
    """The interval widened by one step of floating point on each side."""
    return math.nextafter(lo, -math.inf), math.nextafter(hi, math.inf)


def _enclose(tree, box):
    """A range of the formula on the box, or ``None``."""
    if "input" in tree:
        return box[tree["input"]]
    if "const" in tree:
        value = float(Fraction(str(tree["const"])))
        return _out(value, value)
    op = tree.get("op")
    if op == "pi":
        return _out(math.pi, math.pi)
    args = [_enclose(a, box) for a in tree.get("args", [])]
    if not args or any(a is None for a in args):
        return None
    (a, b), *rest = args
    c, d = rest[0] if rest else (None, None)
    if op == "add":
        return _out(a + c, b + d)
    if op == "sub":
        return _out(a - d, b - c)
    if op == "neg":
        return -b, -a
    if op in ("mul", "div"):
        if op == "div":
            if c <= 0 <= d:
                return None
            c, d = _out(1 / d, 1 / c)
        ends = (a * c, a * d, b * c, b * d)
        return _out(min(ends), max(ends))
    if op == "min":
        return min(a, c), min(b, d)
    if op == "max":
        return max(a, c), max(b, d)
    if op == "abs":
        return (a, b) if a >= 0 else (-b, -a) if b <= 0 else (0.0, max(-a, b))
    if op == "sqrt":
        return None if a < 0 else _out(math.sqrt(a), math.sqrt(b))
    if op == "exp":
        return _out(math.exp(a), math.exp(b))
    if op == "log":
        return None if a <= 0 else _out(math.log(a), math.log(b))
    if op == "pow":
        n = tree.get("n", tree.get("exp"))
        if n is None and c is not None and c == d:
            n = round(c)
        if n is None or n < 0:
            return None
        ends = (a**n, b**n)
        low = 0.0 if n % 2 == 0 and a < 0 < b else min(ends)
        return _out(low, max(ends))
    raise NotImplementedError(f"without independence the producer cannot evaluate {op!r}")


def _stays(tree, box, low, high, depth):
    found = _enclose(tree, box)
    if found is not None and (low is None or found[0] >= low) and (high is None or
                                                                  found[1] <= high):
        return True
    if depth == 0:
        return False
    widths = [hi - lo for lo, hi in box]
    k = widths.index(max(widths))
    middle = (box[k][0] + box[k][1]) / 2
    return all(_stays(tree, box[:k] + [side] + box[k + 1:], low, high, depth - 1)
               for side in ((box[k][0], middle), (middle, box[k][1])))


def _potentials(inputs, bad):
    """Numbers per range, at least 0, that add up to at least 1 on every cell of ``bad``, with the
    least mean: the dual of the worst dependence between the inputs."""
    place = [(k, i) for k, ranges in enumerate(inputs) for i in range(len(ranges))]
    index = {p: r for r, p in enumerate(place)}
    rows = len(place)
    columns = [{index[k, i]: 1 for k, i in enumerate(cell)} for cell in bad]
    columns += [{r: 1} for r in range(rows)]
    costs = [-1] * len(bad) + [0] * rows
    masses = [inputs[k][i][2] for k, i in place]
    prices = _simplex(rows, columns, costs, masses)[1]
    out = [[Fraction(0)] * len(ranges) for ranges in inputs]
    for (k, i), price in zip(place, prices):
        out[k][i] = -Fraction(price)
    return out


def exceedance_probability_certificate(*, formula, inputs, low=None, high=None,
                                       independent=True, at_most=None, split=None) -> dict:
    """An ``exceedance-probability`` certificate.

    ``formula`` as for ``robust_certificate``; ``inputs``: ``(name, ranges)``, each range
    ``(lo, hi, probability)``; ``low`` and ``high``: the limits. With ``independent=False``
    nothing is assumed about how the inputs depend on each other. ``at_most``: the bound to claim
    (default: the one found).

    The cells, one range for each input, are at most 20000."""
    tree = formula.tree if isinstance(formula, Formula) else formula
    exact = [(name, [tuple(Fraction(str(v)) for v in r) for r in ranges])
             for name, ranges in inputs]
    depth = _SPLIT if split is None else split
    limits = [None if v is None else float(Fraction(str(v))) for v in (low, high)]
    table = [ranges for _, ranges in exact]
    cells = list(product(*[range(len(r)) for r in table]))
    if len(cells) > 20000:
        raise ValueError(f"{len(cells)} cells: use fewer ranges (20000 at most)")
    bad = [c for c in cells
           if not _stays(tree, [_out(float(table[k][i][0]), float(table[k][i][1]))
                                for k, i in enumerate(c)], *limits, depth)]
    cert = {"kind": "exceedance-probability", "formula": tree,
            "inputs": [{"name": name, "ranges": [
                {"lo": fraction_text(lo), "hi": fraction_text(hi), "mass": fraction_text(m)}
                for lo, hi, m in ranges]} for name, ranges in exact],
            "independent": bool(independent), "split": depth}
    if low is not None:
        cert["low"] = fraction_text(Fraction(str(low)))
    if high is not None:
        cert["high"] = fraction_text(Fraction(str(high)))
    if independent:
        found = sum((math.prod((table[k][i][2] for k, i in enumerate(c)), start=Fraction(1))
                     for c in bad), Fraction(0))
    else:
        potentials = _potentials(table, bad)
        cert["potentials"] = [[fraction_text(q) for q in u] for u in potentials]
        found = sum((q * r[2] for u, ranges in zip(potentials, table)
                     for q, r in zip(u, ranges)), Fraction(0))
    cert["atMost"] = fraction_text(found if at_most is None else Fraction(str(at_most)))
    return cert
