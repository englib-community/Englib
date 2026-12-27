"""Producer of ``covering-array`` certificates: tests that hold every combination of a few levels.

``covering_plan`` searches for a short plan (one test at a time, each the best of a few tries) and
``covering_certificate`` writes the certificate of a plan, with a proof that each combination left
out is impossible, or raises ``CoveringGap`` with the combinations that are missing.

Factors are a mapping from each name to its levels; a forbidden combination is a mapping from some
factors to a level. Nothing here is trusted: the checker looks at every combination again.
"""

from __future__ import annotations

import itertools
import math
import random
from typing import Mapping, Sequence

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = ["CoveringGap", "covering_certificate", "covering_plan"]

#: How many tests are tried for each one that is kept.
TRIES = 20
#: How many missing combinations a message names.
SHOWN = 5


class CoveringGap(ValueError):
    """The tests miss combinations that a permitted test could have: ``missing``, as mappings."""

    def __init__(self, message: str, missing: list[dict]):
        super().__init__(message)
        self.missing = missing


class _Space:
    """The factors by number, and what the forbidden combinations exclude."""

    def __init__(self, factors: Mapping[str, Sequence[str]], forbidden):
        self.names = list(factors)
        self.levels = [[str(v) for v in factors[n]] for n in self.names]
        for n, ls in zip(self.names, self.levels):
            if not ls or len(set(ls)) != len(ls):
                raise ValueError(f"{n}: at least one level, each once")
        self.known = [self.combo(c) for c in forbidden]
        if any(not c for c in self.known):
            raise ValueError("a forbidden combination without any factor")
        #: The combinations shown impossible, each with the factor that shows it, in order.
        self.steps: list[tuple[frozenset, int]] = []
        self.used = sorted({j for c in self.known for j, _ in c})
        self.memo: dict[frozenset, frozenset | None] = {}
        if self.core(frozenset()) is not None:
            raise ValueError("the forbidden combinations leave no permitted test at all")

    def combo(self, c: Mapping[str, str]) -> frozenset:
        return frozenset((self.names.index(n), self.levels[self.names.index(n)].index(str(v)))
                         for n, v in c.items())

    def words(self, c) -> dict:
        return {self.names[j]: self.levels[j][a] for j, a in sorted(c)}

    def test(self, t: Sequence[str]) -> list[int]:
        if len(t) != len(self.names):
            raise ValueError(f"each test needs {len(self.names)} levels")
        return [ls.index(str(v)) for ls, v in zip(self.levels, t)]

    def core(self, c: frozenset) -> frozenset | None:
        """A part of ``c`` that no permitted test has, or ``None`` if some permitted test has
        ``c``."""
        if not self.known:
            return None
        c = frozenset(p for p in c if p[0] in self.used)
        if c not in self.memo:
            self.memo[c] = self._core(c)
        return self.memo[c]

    def _core(self, c):
        for d in self.known:
            if d <= c:
                return d
        have = {j for j, _ in c}
        # the factor with the fewest levels still free of a forbidden combination
        best = None
        for f in self.used:
            if f not in have:
                free = [a for a in range(len(self.levels[f]))
                        if not any(d <= c | {(f, a)} for d in self.known)]
                if best is None or len(free) < len(best[1]):
                    best = f, free
        if best is None:
            return None
        f, free = best
        for a in free:
            if self.core(c | {(f, a)}) is None:
                return None
        parts = []
        for a in range(len(self.levels[f])):
            d = next(d for d in self.known if d <= c | {(f, a)})
            if d <= c:
                return d
            parts.append(d - {(f, a)})
        new = frozenset().union(*parts)
        self.known.append(new)
        self.steps.append((new, f))
        return new


def _missing(space, tests, t):
    """The combinations of ``t`` levels that are in no test."""
    for S in itertools.combinations(range(len(space.names)), t):
        have = {tuple(x[j] for j in S) for x in tests}
        if len(have) == math.prod(len(space.levels[j]) for j in S):
            continue
        for v in itertools.product(*(range(len(space.levels[j])) for j in S)):
            if v not in have:
                yield frozenset(zip(S, v))


def covering_plan(factors: Mapping[str, Sequence[str]], strength: int = 2, forbidden=(),
                  start: Sequence[Sequence[str]] = (), seed: int = 0) -> list[list[str]]:
    """Tests that have every possible combination of the levels of any ``strength`` factors, after
    those of ``start`` (tests already made). A simple search, one test at a time; it is not the
    shortest plan in general. The time grows with the number of combinations."""
    space = _Space(factors, forbidden)
    k, rng = len(space.names), random.Random(seed)
    if not 1 <= strength <= k:
        raise ValueError(f"strength: from 1 to {k}")
    tests = [space.test(t) for t in start]
    left = dict.fromkeys(c for c in _missing(space, tests, strength) if space.core(c) is None)

    def gain(x, j, a):
        """The new combinations that level ``a`` of ``j`` adds to the levels chosen in ``x``."""
        return sum(frozenset(((j, a), *c)) in left
                   for c in itertools.combinations(x.items(), strength - 1))

    def one(first):
        x = dict(first)
        rest = [j for j in range(k) if j not in x]
        rng.shuffle(rest)
        for j in rest:
            order = list(range(len(space.levels[j])))
            rng.shuffle(order)
            order.sort(key=lambda a: -gain(x, j, a))
            x[j] = next(a for a in order if space.core(frozenset([*x.items(), (j, a)])) is None)
        return x

    while left:
        pool = list(itertools.islice(left, 200))
        best, most = None, -1
        for _ in range(TRIES):
            x = one(rng.choice(pool))
            n = sum(frozenset(c) in left
                    for c in itertools.combinations(sorted(x.items()), strength))
            if n > most:
                best, most = x, n
        for c in itertools.combinations(sorted(best.items()), strength):
            left.pop(frozenset(c), None)
        tests.append([best[j] for j in range(k)])
    return [[space.levels[j][a] for j, a in enumerate(x)] for x in tests]


def covering_certificate(factors: Mapping[str, Sequence[str]], tests: Sequence[Sequence[str]],
                         strength: int = 2, forbidden=(), allow_gaps: bool = False) -> dict:
    """The certificate that ``tests`` have every combination of the levels of any ``strength``
    factors. Each combination that no test has is proved impossible from the ``forbidden`` ones; if
    a permitted test could have it, ``CoveringGap`` is raised, or, with ``allow_gaps``, the
    certificate lists it in ``notCovered``. ``atLeast`` holds the best simple lower bound on the
    number of tests."""
    space = _Space(factors, forbidden)
    if not 1 <= strength <= len(space.names):
        raise ValueError(f"strength: from 1 to {len(space.names)}")
    forbidden_combos = list(space.known)
    plan = [space.test(t) for t in tests]
    for i, x in enumerate(plan):
        c = frozenset(enumerate(x))
        bad = next((d for d in forbidden_combos if d <= c), None)
        if bad is not None:
            raise ValueError(f"test {i} has the forbidden combination {space.words(bad)}")
    gaps = [c for c in _missing(space, plan, strength) if space.core(c) is None]
    if gaps and not allow_gaps:
        words = [space.words(c) for c in gaps]
        raise CoveringGap(f"{len(gaps)} possible combinations of {strength} levels are in no "
                          "test: " + "; ".join(map(str, words[:SHOWN])) +
                          ("; …" if len(gaps) > SHOWN else ""),
                          words)
    cert = {"kind": "covering-array", "strength": strength,
            "factors": [{"name": n, "levels": ls} for n, ls in zip(space.names, space.levels)]}
    if forbidden_combos:
        cert["forbidden"] = [space.words(c) for c in forbidden_combos]
    if space.steps:
        cert["impossible"] = [{"combination": space.words(c), "because": space.names[f]}
                              for c, f in space.steps]
    if gaps:
        cert["notCovered"] = [space.words(c) for c in gaps]
    cert["tests"] = [[space.levels[j][a] for j, a in enumerate(x)] for x in plan]
    best = max(itertools.combinations(range(len(space.names)), strength),
               key=lambda S: len({tuple(x[j] for j in S) for x in plan}))
    cert["atLeast"] = {"factors": [space.names[j] for j in best],
                       "tests": len({tuple(x[j] for j in best) for x in plan})}
    return cert
