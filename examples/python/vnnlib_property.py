#!/usr/bin/env python3
"""Two properties written in VNN-LIB, one proved and one refuted. All data are invented.

VNN-LIB (https://www.vnnlib.org) is the property format of the neural-network verification
competition (arXiv:2301.05815): a text file declares the inputs ``X_i`` and the outputs ``Y_j``
and asserts what a counterexample is, usually a box of inputs and an unsafe set of outputs. The
two properties below are written by hand for a small dense ReLU network (2 inputs, hidden
layers of 4 and 3 neurons, 3 outputs). The unsafe set has two parts: "output 0 is at most 0.1",
or "output 1 is at least output 0 while output 0 is at least 1.5".

- On the box [-0.5, 0.5]² the property holds. ``vnnlib_relu_proofs`` gives one ``relu-proof``
  certificate per part: output 0 stays above 0.1; and, for the second part, neither atom is
  false everywhere, but their sum is (output 1 stays below 1.5). The checker accepts both, and
  ``vnnlib_plan_check`` finds that the two claims are those of the property: the query is
  ``unsat``, there is no counterexample.
- On the box [-1, 1]² the property is false: the producer returns a counterexample, checked in
  exact arithmetic, and no certificate.
- refused: the first certificate with the box of the second property.

Usage:
    python3 vnnlib_property.py            # build, check, print a summary
    python3 vnnlib_property.py --write    # also refresh examples/certificates/

Question: Can a VNN-LIB property of a neural network be proved without trusting the verifier?
Topic: How wrong can a computer model be?
"""

from __future__ import annotations

import copy
import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check
from englib_cert.vnnlib import (VnnlibCounterexample, parse_vnnlib, vnnlib_plan_check,
                                vnnlib_relu_proofs, vnnlib_unsafe)

#: The network: layers (weights, bias), ReLU between them.
NET = [([[1, -1], [1, 1], [-1, 2], [F(1, 2), 1]], [0, F(-1, 2), F(1, 4), 0]),
       ([[1, -1, F(1, 2), 0], [0, 1, -1, 1], [-1, 0, 1, F(1, 2)]], [F(1, 5), 0, F(-1, 10)]),
       ([[1, F(1, 2), -1], [-1, 1, F(1, 2)], [F(1, 2), -1, 1]], [1, 0, F(-1, 2)])]


def vnnlib_text(radius: str) -> str:
    """The property on the box [-radius, radius]², as a VNN-LIB file."""
    return f"""; inputs within {radius} of the origin; the outputs that must not occur
(declare-const X_0 Real)
(declare-const X_1 Real)
(declare-const Y_0 Real)
(declare-const Y_1 Real)
(declare-const Y_2 Real)

(assert (>= X_0 -{radius}))
(assert (<= X_0 {radius}))
(assert (>= X_1 -{radius}))
(assert (<= X_1 {radius}))

; unsafe: output 0 too low, or output 1 wins although output 0 is high
(assert (or (and (<= Y_0 1e-1))
            (and (>= Y_1 Y_0) (>= Y_0 1.5))))
"""


HOLDS = parse_vnnlib(vnnlib_text("0.5"))
FAILS = parse_vnnlib(vnnlib_text("1.0"))
PLAN = vnnlib_relu_proofs(HOLDS, NET, name="VNN-LIB property on the box of radius 0.5")


def refuted():
    """The counterexample that the producer finds for the false property."""
    try:
        vnnlib_relu_proofs(FAILS, NET)
    except VnnlibCounterexample as e:
        return e
    return None


def wider_box():
    """The first certificate, claimed for the box of the false property."""
    c = copy.deepcopy(PLAN[0]["certificate"])
    c["inputLow"], c["inputHigh"] = [-1, -1], [1, 1]
    c["name"] = "VNN-LIB property on the box of radius 1 (false), proof of radius 0.5"
    return c


GOOD = {f"relu_proof_vnnlib_disjunct_{p['disjunct']}": p["certificate"] for p in PLAN}
BAD = {"relu_proof_vnnlib_wider_box": wider_box()}


def main() -> int:
    for p in PLAN:
        c = p["certificate"]
        print(f"disjunct {p['disjunct']}: multipliers {[str(a) for a in p['multipliers']]}, "
              f"claim {c['objective']} · y <= {c['bound']}, {len(c['nodes'])} nodes")
    problems = vnnlib_plan_check(HOLDS, NET, PLAN)
    print("plan against the property:", "as stated" if not problems else problems)
    cex = refuted()
    ok_all = not problems and cex is not None
    if cex is not None:
        print(f"radius 1: {cex}")
        ok_all &= vnnlib_unsafe(FAILS, NET, cex.input) == cex.disjunct
    results = check(list(GOOD.values()) + list(BAD.values()))
    names = list(GOOD) + [f"(should fail) {k}" for k in BAD]
    for name, res in zip(names, results):
        print(f"{name:46s} {res.verdict if res.ok else 'REFUSED: ' + str(res.error)[:120]}")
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
