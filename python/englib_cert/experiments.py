"""Producer of ``design-of-experiments`` certificates: what a plan of tests can estimate.

``factorial_plan`` and ``fractional_plan`` write the usual plans with two levels;
``experiment_certificate`` says, for a plan and a linear model, which effects can be estimated, with
what variance, and which neglected terms are confused with them, or raises ``ExperimentConfused``
with the pair that breaks a claim; ``estimate_effects`` gives the estimates from measured values.

A term is a list of factor names: ``[]`` the mean, ``["A"]`` a main effect, ``["A", "B"]`` an
interaction, ``["A", "A"]`` a quadratic effect. Exact fractions; nothing here is trusted: the
checker computes everything again. """

from __future__ import annotations

import itertools
import math
from fractions import Fraction
from typing import Mapping, Sequence

from ._common import fraction_text, read_fraction

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "ExperimentConfused",
    "estimate_effects",
    "experiment_certificate",
    "factorial_plan",
    "fractional_plan",
]


class ExperimentConfused(ValueError):
    """A claim on the plan is false. ``effect`` and ``term`` are confused: ``term`` adds ``times``
    its size to the estimate of ``effect`` (``times`` is ``None`` when ``effect`` cannot be
    estimated at all, or when the claim is about the resolution: ``term`` is then a product of too
    few factors that does not sum to 0)."""

    def __init__(self, message: str, effect=None, term=None, times=None):
        super().__init__(message)
        self.effect, self.term, self.times = effect, term, times


def term_name(term: Sequence[str]) -> str:
    """A term in words: ``mean``, ``A``, ``A·B``, ``A^2``."""
    out = []
    for f in dict.fromkeys(term):
        n = list(term).count(f)
        out.append(f if n == 1 else f"{f}^{n}")
    return "·".join(out) or "mean"


def factorial_plan(k: int) -> list[list[int]]:
    """All the tests of ``k`` factors with the levels -1 and 1; the last factor changes fastest."""
    return [list(x) for x in itertools.product((-1, 1), repeat=k)]


def fractional_plan(factors: Sequence[str], generators: Mapping[str, Sequence[str]]
                    ) -> list[list[int]]:
    """A fraction of the full plan: the factors that are not in ``generators`` take all their
    levels, and each other factor is the product of the factors named for it. A name ``"-"`` in
    front changes the sign: ``{"D": ["A", "B"], "E": ["-", "A", "C"]}``."""
    base = [f for f in factors if f not in generators]
    out = []
    for x in factorial_plan(len(base)):
        v = dict(zip(base, x), **{"-": -1})
        for f, g in generators.items():
            if any(e not in v for e in g):
                raise ValueError(
                    f"generator of {f}: {list(g)} must name factors with all their levels")
        v.update({f: math.prod(v[e] for e in g) for f, g in generators.items()})
        out.append([v[f] for f in factors])
    return out


def _terms(factors, terms):
    """A list of terms, or all the products of at most that many different factors."""
    if isinstance(terms, int):
        return [list(c) for r in range(terms + 1) for c in itertools.combinations(factors, r)]
    return [list(t) for t in terms]


def _key(term):
    return tuple(sorted(term))


def _column(factors, tests, term):
    j = [factors.index(f) for f in term]
    return [math.prod((x[i] for i in j), start=Fraction(1)) for x in tests]


def _solve(X):
    """For each effect, ``(weights, None)``, or ``(None, change)`` when it cannot be estimated.
    ``X`` holds the columns. Gauss-Jordan elimination of ``[X^T X | 1]``."""
    p = len(X)
    M = [[sum(a * b for a, b in zip(X[i], X[j])) for j in range(p)] +
         [Fraction(int(i == j)) for j in range(p)] for i in range(p)]
    pivots, free = [], []
    for c in range(p):
        r = len(pivots)
        i = next((i for i in range(r, p) if M[i][c] != 0), None)
        if i is None:
            free.append(c)
            continue
        M[r], M[i] = M[i], M[r]
        M[r] = [v / M[r][c] for v in M[r]]
        for i in range(p):
            if i != r and M[i][c] != 0:
                f = M[i][c]
                M[i] = [a - f * b for a, b in zip(M[i], M[r])]
        pivots.append(c)
    changes = []
    for f in free:
        v = [Fraction(int(b == f)) for b in range(p)]
        for r, b in enumerate(pivots):
            v[b] = -M[r][f]
        changes.append(v)
    out = []
    for a in range(p):
        v = next((v for v in changes if v[a] != 0), None)
        if v is not None:
            out.append((None, v))
        else:
            c = M[pivots.index(a)][p:]
            out.append(([sum(u * x[i] for u, x in zip(c, X) if u) for i in range(len(X[0]))], None))
    return out


def _dot(u, v):
    return sum((a * b for a, b in zip(u, v) if a), Fraction(0))


def experiment_certificate(factors: Sequence[str], tests: Sequence[Sequence], model=1,
                           neglected=None, clear: Sequence[tuple[int, int]] = (),
                           resolution=None, require: bool = True) -> dict:
    """What the plan ``tests`` (levels in the order of ``factors``) estimates.

    ``model`` and ``neglected`` are lists of terms, or a number: all the products of at most that
    many different factors (for ``neglected``, those that are not in the model). ``clear`` holds
    pairs ``(m, r)``: the claim that the effects with ``m`` factors are clear of all products of
    ``r`` factors. ``resolution`` is a claimed number, or ``True`` to find it (levels -1 and 1).

    Raises ``ExperimentConfused`` when a claim is false, or, unless ``require`` is false, when an
    effect of the model cannot be estimated."""
    factors = list(factors)
    plan = [[read_fraction(v) for v in x] for x in tests]
    if any(len(x) != len(factors) for x in plan):
        raise ValueError(f"each test needs {len(factors)} levels")
    model = _terms(factors, model)
    known = {_key(t) for t in model}
    outside = [t for t in _terms(factors, neglected if neglected is not None else [])
               if not (isinstance(neglected, int) and _key(t) in known)]
    X = [_column(factors, plan, t) for t in model]
    Z = [_column(factors, plan, t) for t in outside]
    solved = _solve(X)
    entries = []
    for a, (t, (w, change)) in enumerate(zip(model, solved)):
        if w is None:
            if require:
                other = " + ".join(f"{fraction_text(-v / change[a])} {term_name(model[b])}"
                                   for b, v in enumerate(change) if b != a and v != 0) or "0"
                b = next((b for b, v in enumerate(change) if b != a and v != 0), a)
                raise ExperimentConfused(
                    f"{term_name(t)} cannot be estimated: in every test, {term_name(t)} = {other}",
                    t, model[b])
            entries.append({"effect": t, "estimable": False})
            continue
        e = {"effect": t, "variance": fraction_text(_dot(w, w))}
        al = [(u, _dot(w, z)) for u, z in zip(outside, Z)]
        al = [{"term": u, "times": fraction_text(v)} for u, v in al if v != 0]
        if al:
            e["aliases"] = al
        entries.append(e)
    for m, r in clear:
        for S in itertools.combinations(factors, r):
            col = _column(factors, plan, S)
            for t, (w, _) in zip(model, solved):
                if len(t) != m or len(set(t)) != m or _key(t) == _key(S):
                    continue
                v = None if w is None else _dot(w, col)
                if v != 0:
                    raise ExperimentConfused(
                        f"{term_name(t)} is not clear of {term_name(S)}: " + (
                            f"{term_name(t)} cannot be estimated" if v is None else
                            f"{term_name(S)} adds {fraction_text(v)} times its size to the "
                            "estimate"),
                        t, list(S), v)
    cert = {"kind": "design-of-experiments", "factors": factors,
            "tests": [[fraction_text(v) for v in x] for x in plan], "model": entries}
    if outside:
        cert["neglected"] = outside
    if clear:
        cert["clear"] = [{"effects": m, "of": r} for m, r in clear]
    if resolution is not None:
        if any(v not in (-1, 1) for x in plan for v in x):
            raise ValueError("resolution: for plans with the levels -1 and 1 only")
        limit = len(factors) if resolution is True else resolution
        found = next(((r, S) for r in range(1, limit + 1)
                      for S in itertools.combinations(factors, r)
                      if sum(_column(factors, plan, S)) != 0), None)
        if found is None:
            raise ExperimentConfused(
                "no resolution: every product of factors sums to 0 (a full plan)"
                if resolution is True
                else f"the resolution is higher than {resolution}")
        if resolution is not True and found[0] != resolution:
            raise ExperimentConfused(
                f"the resolution is {found[0]}, not {resolution}: {term_name(found[1])} does not "
                "sum to 0", None, list(found[1]))
        cert["resolution"] = found[0]
    return cert


def estimate_effects(cert: dict, measured: Sequence) -> list[tuple[list[str], Fraction | None]]:
    """The least-squares estimate of each effect of the model from the measured value of each test,
    as ``(effect, estimate)``; ``None`` for an effect that the plan cannot estimate. Each is the
    size of the effect plus those of its ``aliases`` times their numbers, plus the scatter of the
    tests."""
    y = [read_fraction(v) for v in measured]
    if len(y) != len(cert["tests"]):
        raise ValueError(f"{len(cert['tests'])} tests need as many values, got {len(y)}")
    plan = [[read_fraction(v) for v in x] for x in cert["tests"]]
    model = [e["effect"] for e in cert["model"]]
    solved = _solve([_column(cert["factors"], plan, t) for t in model])
    return [(t, None if w is None else _dot(w, y)) for t, (w, _) in zip(model, solved)]
