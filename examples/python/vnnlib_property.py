#!/usr/bin/env python3
"""Two properties written in VNN-LIB, one proved and one refuted. All data are invented.

VNN-LIB (https://www.vnnlib.org) is the property format of the neural-network verification
competition (arXiv:2301.05815): a text file declares the inputs ``X_i`` and the outputs ``Y_j``
and asserts what a counterexample is, usually a box of inputs and an unsafe set of outputs. The
two properties below are written by hand for a small dense ReLU network (2 inputs, hidden
layers of 4 and 3 neurons, 3 outputs). The unsafe set has two parts: "output 0 is at most 0.1",
or "output 1 is at least output 0 while output 0 is at least 1.5".

- On the box [-0.5, 0.5]² the property holds: one ``vnnlib-proof`` certificate, with the text of the
  property, the network and a proof for each part. Output 0 stays above 0.1; and, for the second
  part, neither atom is false everywhere, but at each input at least one of them is. The checker reads
  the text itself: the query is ``unsat``, there is no counterexample.
- On the box [-1, 1]² the property is false: the producer returns a counterexample, checked in
  exact arithmetic, and no certificate.
- refused: the same proof with the text of the second property, and with a stricter unsafe set.

Usage:
    python3 vnnlib_property.py            # build, check, print a summary
    python3 vnnlib_property.py --write    # also refresh examples/certificates/

Question: Can a VNN-LIB property of a neural network be proved without trusting the verifier?
Topic: How wrong can a computer model be?
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check
from englib_cert.vnnlib import (VnnlibCounterexample, parse_vnnlib, vnnlib_proof_certificate,
                                vnnlib_unsafe)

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


HOLDS, FAILS = vnnlib_text("0.5"), vnnlib_text("1.0")
PROOF = vnnlib_proof_certificate(HOLDS, NET, name="Invented property, box of radius 0.5")


def refuted():
    """The counterexample that the producer finds for the false property."""
    try:
        vnnlib_proof_certificate(FAILS, NET)
    except VnnlibCounterexample as e:
        return e
    return None


GOOD = {"vnnlib_proof": PROOF}
BAD = {
    "vnnlib_proof_wider_box": dict(PROOF, property=FAILS, name="The proof of radius 0.5, radius 1"),
    "vnnlib_proof_stricter": dict(PROOF, property=HOLDS.replace("(<= Y_0 1e-1)", "(<= Y_0 1)"),
                                  name="Output 0 at most 1 is unsafe: false at some input"),
}


def main() -> int:
    for i, nodes in enumerate(PROOF["proofs"]):
        print(f"disjunct {i}: {len(nodes)} nodes")
    cex = refuted()
    ok_all = cex is not None
    if cex is not None:
        print(f"radius 1: {cex}")
        ok_all &= vnnlib_unsafe(parse_vnnlib(FAILS), NET, cex.input) == cex.disjunct
    results = check(list(GOOD.values()) + list(BAD.values()))
    names = list(GOOD) + [f"(should fail) {k}" for k in BAD]
    for name, res in zip(names, results):
        print(f"{name:40s} {res.verdict if res.ok else 'REFUSED: ' + str(res.error)[:120]}")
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
