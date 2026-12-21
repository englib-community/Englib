#!/usr/bin/env python3
"""Can a warehouse keep 62 kinds of bolts instead of 134, at a proved cost?

From the cheapest bolt for every use to at most 62 kinds, with a proved bound on how much
cheaper any choice of 62 kinds could be, and the extra cost of the parts within tolerances:
each use at most 1 % of the parts cost of the cheapest design above its own cheapest bolt (a
rare use may take a clearly stronger bolt), all uses together at most 3 % (the defaults of
``reduce_variety``, a project choice). Without the tolerances, 40 kinds would do, but with
about 9 % more spent on parts. All data are invented (sizes, loads, prices, and the cost of
keeping a kind).

A bolt may serve a use if its diameter is the one of the hole, its length is at least the grip
plus the nut and at most 15 mm more, and its proof load is at least the use's design load.

Usage:
    python3 variety_reduction.py            # build, check, print a summary
    python3 variety_reduction.py --write    # also refresh examples/certificates/

Needs NumPy and SciPy (linear programs).

Topic: Money, projects and planning
"""

from __future__ import annotations

import copy
import json
import random
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, PartType, PartUse, allowed_types, check, reduce_variety,
                         variety_bound, variety_cost, variety_reduction_certificate)

PROPERTIES = ["diameter (mm)", "length (mm)", "proof load (kN)"]
RULES = [(0, "equal"), (1, "atLeast"), (1, "atMost"), (2, "atLeast")]
DIAMETERS = [6, 8, 10, 12, 16]
LENGTHS = range(20, 125, 5)
LEVELS = [F(3, 10), F(1, 2), F(7, 10)]  # invented proof load per mm² of diameter squared, kN
TYPE_COST = F(40)  # invented cost of keeping one kind of bolt


def catalog():
    """Candidate bolts: every diameter, length and strength level (invented prices)."""
    return [PartType(f"M{d}x{L} L{k + 1}", (d, L, lv * d * d),
                     F(2, 100) + F(d * d * L, 200000) * (1 + F(2, 5) * k), TYPE_COST)
            for d in DIAMETERS for L in LENGTHS for k, lv in enumerate(LEVELS)]


def uses(n=180, seed=7):
    """Invented uses: a hole diameter, a grip, a design load and a yearly quantity."""
    rnd = random.Random(seed)
    out = []
    for i in range(n):
        d = rnd.choice(DIAMETERS)
        grip = rnd.randrange(12, 100)
        load = F(rnd.randrange(20, 70), 100) * d * d * F(1, 1)
        load = min(load, LEVELS[-1] * d * d)
        out.append(PartUse(f"joint {i + 1}", F(rnd.randrange(50, 2000)),
                           (d, grip + 8, grip + 23, load)))
    return out


def main() -> int:
    types, need = catalog(), uses()
    allowed = allowed_types(types, need, RULES)
    free = [min(a, key=lambda t: types[t].unit_cost) for a in allowed]
    print(f"cheapest bolt for every use: {len(set(free))} kinds, "
          f"cost {float(variety_cost(types, need, set(free), free)):.0f}")
    K = 62
    chosen, assign = reduce_variety(types, need, RULES, K)
    bound = variety_bound(types, need, RULES, K)
    cost = variety_cost(types, need, chosen, assign)
    lower = sum(bound[0]) - K * bound[1]
    print(f"at most {K} kinds (thresholded relaxation): {len(chosen)} kinds, cost "
          f"{float(cost):.0f}; no choice of {K} kinds costs less than {float(lower):.0f}")
    good = variety_reduction_certificate(PROPERTIES, types, need, RULES, K, chosen, assign, bound)
    fewer = dict(good, maxTypes=len(chosen) - 1)
    short = copy.deepcopy(good)  # a kept bolt of the right diameter, but too short
    i, t = next((i, t) for i, u in enumerate(need) for t in chosen
                if types[t].values[0] == u.need[0] and types[t].values[1] < u.need[1])
    short["assign"][i] = t
    loose = reduce_variety(types, need, RULES, 40, tolerance=None)  # 40 kinds, 9 % extra
    over = variety_reduction_certificate(PROPERTIES, types, need, RULES, 40, *loose)
    greedy = copy.deepcopy(good)
    greedy["prices"][0] = {"num": 10**6, "den": 1}  # a use priced far above any bolt
    GOOD = {"variety_reduction_bolts": good}
    BAD = {"variety_reduction_too_many": fewer, "variety_reduction_short_bolt": short,
           "variety_reduction_bad_prices": greedy, "variety_reduction_over_tolerance": over}
    results = check(list(GOOD.values()) + list(BAD.values()))
    names = list(GOOD) + [f"(should fail) {k}" for k in BAD]
    ok_all = True
    for name, res in zip(names, results):
        print(f"{name:44s} {res.verdict if res.ok else 'REFUSED: ' + str(res.error)}")
        ok_all &= res.ok != name.startswith("(should fail)")
    if "--write" in sys.argv:
        out = ENGLIB_HOME / "examples" / "certificates"
        for prefix, certs in (("valid", GOOD), ("invalid", BAD)):
            for name, c in certs.items():
                (out / f"{prefix}_{name}.json").write_text(json.dumps(c, indent=1) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
