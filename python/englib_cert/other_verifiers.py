"""From the sub-problems that another verifier proved to the ``hints`` of the producers of
``net-graph-proof`` and ``onnx-vnnlib-proof``.

A verifier that splits a problem in cases (*branch and bound*) ends with a list of cases, each
proved by a bound: a part of the input box, the signs assumed of some ReLUs, and the slopes of the
lines below the others. ``verifier_hints`` finds the tree of splits again from this list. Nothing in
it is trusted: the producer proves each case again with its own bounds, goes on where they are not
enough, and the checker computes everything exactly.

The list can come from any verifier. ``examples/python/recorders/record_abcrown.py`` records that of
α,β-CROWN, which has no option to write it.
"""

from __future__ import annotations

from fractions import Fraction
from pathlib import Path
from typing import Mapping, Sequence

from .vnnlib import parse_vnnlib

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = ["verifier_hints"]

#: Relative differences up to this one between a claim of the verifier and one of the property, or
#: between two boxes, are those of single precision.
SINGLE = 1e-5


def _cut(leaves):
    """A cut of an input that crosses the box of no leaf, the one that parts them best: the input,
    the value and the leaves on each side. None if there is no such cut."""
    best, n = None, len(leaves)
    for j in range(len(leaves[0]["low"])):
        order = sorted(leaves, key=lambda t: t["low"][j])
        end = order[0]["high"][j]
        for k in range(1, n):
            v = order[k]["low"][j]
            if v >= end and (best is None or abs(2 * k - n) < best[0]):
                best = abs(2 * k - n), j, v, order[:k], order[k:]
            end = max(end, order[k]["high"][j])
    return best and best[1:]


def _tree(leaves) -> dict:
    """The tree of splits with these leaves. Each has a dictionary ``signs``: what is left of it."""
    leaves = list(leaves)
    # The first splits of a tree are on inputs: those on neurons are under them.
    if len(leaves) > 1 and all("low" in t for t in leaves):
        cut = _cut(leaves)
        if cut:
            j, v, below, above = cut
            return {"split": ["input", j], "value": v, "below": _tree(below), "above": _tree(above)}
    if not leaves:
        return {}
    # The split at the root of a tree on neurons is in all its leaves.
    common = set(leaves[0]["signs"])
    for t in leaves[1:]:
        common &= set(t["signs"])
    if not common:
        slopes = leaves[0].get("slopes") if len(leaves) == 1 else None
        return {"slopes": slopes} if slopes else {}

    def even(key):
        return abs(sum(t["signs"][key] for t in leaves)), key

    # the first split of all the leaves, if the order of their signs is that of the splits
    first = {next(iter(t["signs"])) for t in leaves}
    key = first.pop() if len(first) == 1 else min(common, key=even)
    sides: dict = {-1: [], 1: []}
    for t in leaves:
        sides[t["signs"].pop(key)].append(t)
    return {"split": list(key), "below": _tree(sides[-1]), "above": _tree(sides[1])}


def _row(values):
    top = max(abs(v) for v in values[:-1])
    return tuple(v / (top or 1) for v in values)


def _near(a, b) -> bool:
    return len(a) == len(b) and all(abs(v - w) <= SINGLE * (1 + abs(w)) for v, w in zip(a, b))


def verifier_hints(leaves: Sequence[Mapping], property=None):
    """The ``hints`` for the sub-problems ``leaves`` that a verifier proved.

    Each is a dictionary with what the verifier assumed there, all optional:

    - ``low``, ``high``: the box of the inputs (all the leaves have it, or none);
    - ``signs``: triples ``[k, j, s]``, the input of ReLU ``j`` of the ``k``-th layer of ReLUs being
      at least 0 with ``s = 1`` and at most 0 with ``s = -1``, best in the order of the splits;
    - ``slopes``: pairs ``[k, values]``, the slopes between 0 and 1 of the lines below the ReLUs of
      layer ``k``, ``None`` where there is none;
    - ``claims``: rows ``[c_1, …, c_m, b]``: one of the ``c · y > b`` was proved. They tell of which
      disjunct of the property the leaf is.

    Without ``property`` the result is one tree, for ``net_graph_proof_certificate``. With the path
    of a VNN-LIB file (version 1), it is the list of the trees of its disjuncts, for
    ``onnx_vnnlib_proof_certificate``; ``{}`` where the verifier gave nothing. Leaves that do not
    cover all the cases, from a verifier that was stopped, give the splits that are known: the
    producer searches the rest. Raises ``ValueError`` for a leaf of no disjunct."""
    own = []
    for t in leaves:
        t = {**t, "signs": {(int(k), int(j)): 1 if s > 0 else -1 for k, j, s in t.get("signs", ())}}
        own.append(t)
    if property is None:
        return _tree(own)
    prop = parse_vnnlib(Path(property).read_text())
    wanted = []
    for conj in prop.disjuncts:
        rows = {_row([float(c) for c in a.y_coef] + [float(a.bound)])
                for a in conj if any(a.y_coef)}
        box = []
        for a in conj:
            terms = [(j, c) for j, c in enumerate(a.x_coef) if c]
            if len(terms) == 1 and not any(a.y_coef):
                j, c = terms[0]
                box.append((j, 1 if c > 0 else -1, float(Fraction(a.bound) / c)))
        wanted.append((rows, box))
    parts: list = [[] for _ in wanted]
    for n, t in enumerate(own):
        rows = {_row(r) for r in t.get("claims", ())}
        for (want, box), part in zip(wanted, parts):
            if rows and not (len(rows) == len(want)
                             and all(any(_near(r, w) for w in want) for r in rows)):
                continue
            if "low" in t and any(s * (t["high" if s > 0 else "low"][j] - v)
                                  > SINGLE * (1 + abs(v)) for j, s, v in box):
                continue
            part.append(t)
            break
        else:
            raise ValueError(f"leaf {n}: its claims and its box are those of no disjunct")
    return [_tree(part) for part in parts]
