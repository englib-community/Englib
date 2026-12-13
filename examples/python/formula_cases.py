#!/usr/bin/env python3
"""Is a design rule written as a table of cases well formed?

A reduction factor χ of a member's strength depends on its slenderness λ (from 0 to 3) and on an
imperfection factor α (from 0.2 to 0.8), through two cases: stocky members (λ ≤ 0.2) keep their
full strength, χ = 1; slender ones (λ > 0.2) get χ = 1 / (1 + α (λ − 0.2) + (λ − 0.2)²). The
formula is invented for the example; it is not taken from any code.

The checker proves that exactly one case applies at every (λ, α) of the domain, that χ is
between 0 and 1 and has no division by zero, that it falls as λ grows in the slender case, and
that the two cases meet at λ = 0.2 without a jump.

Refused: a table with a gap at λ = 0.2 (both cases exclude it), one where both cases include it,
a slender formula scaled by 0.95 (a jump at the join), a claim that χ grows with λ, and a
formula that divides by zero inside its region.

Usage:
    python3 formula_cases.py            # build, check, print a summary
    python3 formula_cases.py --write    # also refresh examples/certificates/

Topic: Beams, columns, frames and trusses
"""

from __future__ import annotations

import json
import sys
from copy import deepcopy
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, case, check, formula_cases_certificate, inp, when

LAM, ALPHA = 0, 1
LIMIT = F(1, 5)                              # the slenderness where the cases meet
INPUTS = [("slenderness", 0, 3), ("imperfection", F(1, 5), F(4, 5))]


def slender_formula(scale=1):
    d = inp(LAM) - LIMIT
    return scale / (1 + inp(ALPHA) * d + d ** 2)


def table(stocky_when, slender_when, slender=None, monotone="decreasing"):
    cases = [case("stocky", [stocky_when], 1 + 0 * inp(LAM), low=0, high=1),
             case("slender", [slender_when], slender if slender is not None else slender_formula(), low=0, high=1)]
    return formula_cases_certificate(inputs=INPUTS, cases=cases,
                                     monotone=[(LAM, monotone, [1])],
                                     joins=[(0, 1, LAM, LIMIT, 0)])


def main() -> int:
    good = table(when(LAM, le=LIMIT), when(LAM, gt=LIMIT))
    gap = table(when(LAM, lt=LIMIT), when(LAM, gt=LIMIT))
    overlap = table(when(LAM, le=LIMIT), when(LAM, ge=LIMIT))
    jump = table(when(LAM, le=LIMIT), when(LAM, gt=LIMIT), slender=slender_formula(F(95, 100)))
    grows = table(when(LAM, le=LIMIT), when(LAM, gt=LIMIT), monotone="increasing")
    pole = deepcopy(good)
    pole["cases"][1]["formula"] = (1 / (inp(LAM) - 1)).tree
    pole["cases"][1].pop("low"), pole["cases"][1].pop("high")
    pole.pop("monotone"), pole.pop("joins")
    bad = {"cases_gap": gap, "cases_overlap": overlap, "cases_jump": jump,
           "cases_grows": grows, "cases_pole": pole}
    results = check([good] + list(bad.values()))
    names = ["cases_reduction"] + [f"(should fail) {k}" for k in bad]
    ok_all = True
    for name, res in zip(names, results):
        print(f"{name:28s} {res.verdict if res.ok else 'REFUSED: ' + str(res.error)}")
        ok_all &= res.ok != name.startswith("(should fail)")
    if "--write" in sys.argv:
        out = ENGLIB_HOME / "examples" / "certificates"
        (out / "valid_cases_reduction.json").write_text(json.dumps(good, indent=1) + "\n")
        for name, c in bad.items():
            (out / f"invalid_{name}.json").write_text(json.dumps(c, indent=1) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
