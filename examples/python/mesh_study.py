#!/usr/bin/env python3
"""Code and solution verification of a time integrator, in exact fractions.

Heun's method (second order) solves y' = y, y(0) = 1 up to t = 1 with steps 1/4 to 1/32. Code
verification: the error against the exact solution e falls like h² (``order-of-accuracy``).
Solution verification, as if e were unknown: three step sizes give the grid convergence index of
y(1) (``grid-convergence``), and the true error is indeed below it.

Usage:
    python3 mesh_study.py            # build, check, print a summary
    python3 mesh_study.py --write    # also refresh examples/certificates/

Question: Does a code reach its formal order, and how large is the numerical error of a result?
Topic: How wrong can a computer model be?
"""

from __future__ import annotations

import json
import math
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, check, grid_convergence_certificate,
                         grid_convergence_index, order_of_accuracy_certificate)

#: e to 40 decimals (Taylor sum, error below 1/40!): the exact solution at t = 1.
E = sum(F(1, math.factorial(k)) for k in range(40))


def heun(steps: int) -> F:
    """y(1) by Heun's method for y' = y, in exact fractions."""
    h, y = F(1, steps), F(1)
    for _ in range(steps):
        y = y + h / 2 * (y + (y + h * y))
    return y


def rounded(x: F, digits: int = 9) -> F:
    """x to a few decimals, as a solver would print it."""
    return F(round(x * 10 ** digits), 10 ** digits)


STEPS = [4, 8, 16, 32]
LEVELS = [(F(1, n), rounded(abs(heun(n) - E))) for n in STEPS]
FINE_FIRST = [rounded(heun(n)) for n in (32, 16, 8)]


def order(levels=LEVELS, formal=2, tolerance=F(1, 10)):
    """The order of accuracy study."""
    return order_of_accuracy_certificate(levels=levels, formal_order=formal, tolerance=tolerance,
                                         quantity="error of y(1)")


def gci(solutions=FINE_FIRST, uncertainty=None):
    """The grid convergence index of y(1), steps 1/32, 1/16, 1/8."""
    return grid_convergence_certificate(solutions=solutions, refinement_ratio=2, formal_order=2,
                                        uncertainty=uncertainty, quantity="y(1)")


GOOD = {"order_of_accuracy_heun": order(), "grid_convergence_heun": gci(),
        "grid_convergence_two_meshes": gci(solutions=FINE_FIRST[:2])}
BAD = {"order_of_accuracy_first_order": order(formal=1),
       "grid_convergence_too_small": gci(uncertainty=F(1, 10 ** 5)),
       "grid_convergence_oscillating": gci(solutions=[F(1), F(11, 10), F(95, 100)],
                                           uncertainty=1)}


def main() -> int:
    info = grid_convergence_index(FINE_FIRST, 2, 2)
    print(f"observed order {info['observed']:.4f}, case {info['case']}, "
          f"GCI {float(info['gci']):.3e}, true error {float(abs(heun(32) - E)):.3e}\n")
    results = check(list(GOOD.values()) + list(BAD.values()))
    names = list(GOOD) + [f"(should fail) {k}" for k in BAD]
    ok_all = True
    for name, res in zip(names, results):
        print(f"{name:46s} {res.verdict if res.ok else 'REFUSED: ' + str(res.error)}")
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
