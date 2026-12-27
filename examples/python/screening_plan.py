#!/usr/bin/env python3
"""What seven factors in eight tests can and cannot tell.

A machine closes pouches by heat, and the seal is sometimes too weak. Seven settings may matter. All
the combinations of two levels would take 128 tests; a fractional plan takes 8. The price is known
before any test is made: each estimate is the sum of an effect and of three interactions.

All data are INVENTED: a formula in this file plays the part of reality.

1. **Eight tests.** The plan and everything it confuses, checked. In the invented reality, heat and
   pressure help each other (an interaction). The plan gives this effect to the cooling air, which
   does nothing.
2. **Eight more tests, all levels reversed** (a fold-over), made on another day. The day is an
   eighth factor. Every main effect is now clear of every interaction of two factors: the cooling
   air is cleared, and the interactions are found in groups. The settings that matter are heat,
   pressure and time.

The seven factors were reduced to three by tests, not by proof: `few_tests.py` proves a bound for
the three, if the others are kept at one level or their effect is counted in the uncertainty.

Usage:
    python3 screening_plan.py            # plan, estimate, check, print a summary
    python3 screening_plan.py --write    # also refresh examples/certificates/

Question: Which of many factors matter, from few tests, and which effects does the plan confuse?
Topic: How wrong can a computer model be?
"""

from __future__ import annotations

import copy
import json
import random
import sys

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, ExperimentConfused, check, estimate_effects,
                         experiment_certificate, fractional_plan)

#: Seven settings; level -1 is the present one, +1 the one tried.
FACTORS = ["heat", "pressure", "time", "cooling", "film", "coating", "shift"]
GENERATORS = {"cooling": ["heat", "pressure"], "film": ["heat", "time"],
              "coating": ["pressure", "time"], "shift": ["heat", "pressure", "time"]}
#: The scatter of one test (N), its standard deviation.
SCATTER = 0.3


def seal_strength(x, rng):
    """The invented reality (N per 15 mm of width): never shown to the plan."""
    heat, pressure, time = x[:3]
    return round(24 + 3 * heat + 1.2 * pressure + 2 * time + 2.5 * heat * pressure +
                 rng.gauss(0, SCATTER), 2)


def name(term):
    return "·".join(term) or "mean"


rng = random.Random(7)

# --- eight tests ---------------------------------------------------------------------------------

PLAN = fractional_plan(FACTORS, GENERATORS)
CERT = experiment_certificate(FACTORS, PLAN, model=1, neglected=2, clear=[(0, 1), (0, 2)],
                              resolution=True)
STRENGTH = [seal_strength(x, rng) for x in PLAN]
FIRST = estimate_effects(CERT, STRENGTH)
try:
    experiment_certificate(FACTORS, PLAN, model=1, neglected=2, clear=[(1, 2)])
    CONFUSED = None
except ExperimentConfused as e:
    CONFUSED = e

# --- the levels reversed, on another day
# -----------------------------------------------------------

FACTORS2 = FACTORS + ["day"]
PLAN2 = [x + [-1] for x in PLAN] + [[-v for v in x] + [1] for x in PLAN]
STRENGTH2 = STRENGTH + [seal_strength(x, rng) for x in PLAN2[8:]]
CERT2 = experiment_certificate(FACTORS2, PLAN2, model=1, neglected=2, clear=[(1, 2)],
                               resolution=True)
SECOND = estimate_effects(CERT2, STRENGTH2)
#: One interaction of each group of four that this plan confuses: those of heat.
PAIRS = [["heat", f] for f in FACTORS2[1:]]
CERT3 = experiment_certificate(
    FACTORS2, PLAN2, model=[[], *[[f] for f in FACTORS2], *PAIRS],
    neglected=[[a, b] for i, a in enumerate(FACTORS2) for b in FACTORS2[i + 1:] if a != "heat"])
THIRD = estimate_effects(CERT3, STRENGTH2)


# --- certificates
# ----------------------------------------------------------------------------------

def edited(cert, change):
    c = copy.deepcopy(cert)
    change(c)
    return c


GOOD = {"design_of_experiments_screening": CERT, "design_of_experiments_foldover": CERT2,
        "design_of_experiments_interactions": CERT3}
BAD = {
    # "the eight tests keep the main effects apart from the interactions"
    "design_of_experiments_clear": edited(
        CERT, lambda c: c["clear"].append({"effects": 1, "of": 2})),
    # an interaction confused with an effect, not mentioned
    "design_of_experiments_alias": edited(CERT, lambda c: c["model"][4]["aliases"].pop(0)),
    # "the cooling and the interaction of heat and pressure can both be found in the eight tests"
    "design_of_experiments_both": edited(CERT, lambda c: (
        c["model"].append({"effect": ["heat", "pressure"], "variance": 0.125}),
        c["neglected"].remove(["heat", "pressure"]),
        c["model"][4]["aliases"].pop(0))),
    # a resolution too high
    "design_of_experiments_resolution": edited(CERT, lambda c: c.__setitem__("resolution", 4)),
}


def main() -> int:
    print("eight tests: the estimate of each effect (N), and what it really is")
    for (t, v), e in zip(FIRST, CERT["model"]):
        also = "".join(f" + {name(a['term'])}" for a in e.get("aliases", []))
        print(f"  {name(t):9s} {float(v):6.2f}   {name(t)}{also}")
    print(f"the cooling air seems to matter; but {CONFUSED}")
    print("\nsixteen tests: main effects clear of all interactions of two factors")
    for t, v in SECOND:
        print(f"  {name(t):9s} {float(v):6.2f}")
    print("and the interactions, each the sum of a group of four:")
    for (t, v), e in list(zip(THIRD, CERT3["model"]))[9:]:
        also = "".join(f" + {name(a['term'])}" for a in e.get("aliases", []))
        print(f"  {float(v):6.2f}   {name(t)}{also}")
    print()
    results = check(list(GOOD.values()) + list(BAD.values()))
    names = list(GOOD) + [f"(should fail) {k}" for k in BAD]
    ok_all = True
    for n, res in zip(names, results):
        print(f"{n:50s} {res.verdict if res.ok else 'REFUSED: ' + str(res.error)}")
        ok_all &= res.ok != n.startswith("(should fail)")
    if "--write" in sys.argv:
        out = ENGLIB_HOME / "examples" / "certificates"
        for prefix, certs in (("valid", GOOD), ("invalid", BAD)):
            for n, c in certs.items():
                (out / f"{prefix}_{n}.json").write_text(
                    json.dumps(c, ensure_ascii=False) + "\n", encoding="utf-8")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
