#!/usr/bin/env python3
"""How far a usual plan of tests is from the best one for a curved response.

The strength of a glued joint depends on the temperature and the time of the cure, and falls again
when either is too high. A quadratic model has six coefficients: the mean, two slopes, an
interaction and two curvatures. Where should the tests be made? The strength itself is not needed to
answer: the plan and the model decide.

1. **The best shares** of the tests, on the whole square of temperatures and times (coded from -1 to
   1): a certificate proves that no plan does better by more than a few parts in a hundred thousand.
2. **A usual plan**: four corners, four middles of the sides and the centre five times, 13 tests. It
   is about 82 % as good as the best: the same precision needs about a fifth more tests. The
   certificate proves a little less (58 %), without knowing the best plan.
3. **Thirteen tests chosen better**, found by a simple search.
4. **A domain with a corner cut off**: at high temperature the glue burns if the cure is long. The
   tests may be made at a list of points, in degrees and minutes.

Usage:
    python3 optimal_design.py            # search, prove, check, print a summary
    python3 optimal_design.py --write    # also refresh examples/certificates/

Question: Where should I make my tests to fit a curved model, and how much is lost with a usual
plan? Topic: How wrong can a computer model be? """

from __future__ import annotations

import copy
import json
import sys

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, check, optimal_design_certificate, optimal_plan,
                         quadratic_model, relative_efficiency)

NAMES = ["temperature", "time"]
MODEL = quadratic_model(NAMES)
SQUARE = {"temperature": (-1, 1), "time": (-1, 1)}

BEST = optimal_plan(SQUARE, MODEL)
BEST_CERT = optimal_design_certificate(SQUARE, MODEL, BEST)

USUAL = [([a, b], 1) for a in (-1, 0, 1) for b in (-1, 0, 1) if (a, b) != (0, 0)] + [([0, 0], 5)]
USUAL_CERT = optimal_design_certificate(SQUARE, MODEL, USUAL)
THIRTEEN = optimal_plan(SQUARE, MODEL, tests=13)
THIRTEEN_CERT = optimal_design_certificate(SQUARE, MODEL, THIRTEEN)

#: Degrees Celsius and minutes where the glue does not burn.
SAFE = [[t, m] for t in range(120, 181, 10) for m in range(10, 61, 10)
        if (t - 120) + (m - 10) <= 80]
BURN = optimal_plan(NAMES, MODEL, candidates=SAFE)
BURN_CERT = optimal_design_certificate(NAMES, MODEL, BURN, candidates=SAFE)


# --- certificates
# ----------------------------------------------------------------------------------

def edited(cert, change):
    c = copy.deepcopy(cert)
    change(c)
    return c


GOOD = {"optimal_design_best": BEST_CERT, "optimal_design_usual": USUAL_CERT,
        "optimal_design_candidates": BURN_CERT}
BAD = {
    # "the usual plan is 90 % as good as the best"
    "optimal_design_claim": edited(USUAL_CERT, lambda c: c.__setitem__("efficiency", 0.9)),
    # no test inside: the curvatures cannot be found
    "optimal_design_corners": edited(BEST_CERT, lambda c: c.__setitem__(
        "tests", [t for t in c["tests"] if 0 not in t["at"]])),
    # a test where the glue burns
    "optimal_design_outside": edited(BURN_CERT, lambda c: c["tests"].append(
        {"at": [180, 60], "times": 1})),
}


def show(plan):
    n = sum(v for _, v in plan)
    return ", ".join(f"({', '.join(f'{float(v):g}' for v in x)}): {100 * float(v / n):.1f} %"
                     for x, v in plan)


def main() -> int:
    print(f"best shares: {show(BEST)}")
    print(f"  proved: at least {float(BEST_CERT['efficiency']):.6f} of the best")
    for name, plan, cert in (("usual plan", USUAL, USUAL_CERT),
                             ("13 tests chosen", THIRTEEN, THIRTEEN_CERT)):
        e = cert["efficiency"]
        n, _, d = str(e).partition("/")
        print(f"{name}: {relative_efficiency(NAMES, MODEL, plan, BEST):.3f} as good as those "
              f"shares; "
              f"proved without them: at least {float(n) / float(d or 1):.3f}")
    print("  " + ", ".join(f"({float(x[0]):g}, {float(x[1]):g}) x {n}" for x, n in THIRTEEN))
    print(f"with the corner cut off: {show(BURN)}\n")
    results = check(list(GOOD.values()) + list(BAD.values()))
    names = list(GOOD) + [f"(should fail) {k}" for k in BAD]
    ok_all = True
    for n, res in zip(names, results):
        print(f"{n:42s} {res.verdict if res.ok else 'REFUSED: ' + str(res.error)}")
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
