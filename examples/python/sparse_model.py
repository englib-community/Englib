#!/usr/bin/env python3
"""Which terms does a reaction rate need, and is there a simpler law that fits the data?

An invented experiment: the rate of a reaction is measured at 60 concentrations of two species
A and B (mol/L), with a measurement error of at most 0.01. The rate is in fact 0.8 A - 1.5 A B
(unknown to the fit). Among the 10 monomials of A and B up to degree 3, sparse identification
(the thresholded least squares of SINDy) finds two terms; the certificate proves that the model
is within 0.02 of every measured rate and that no model with fewer terms of that library is.

Usage:
    python3 sparse_model.py            # build, check, print a summary
    python3 sparse_model.py --write    # also refresh examples/certificates/

Needs NumPy and SciPy.

Topic: Chemical and food processes
"""

from __future__ import annotations

import copy
import json
import random
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import fraction_text, read_fraction, ENGLIB_HOME, check, monomials, sparse_model_certificate

VARIABLES = ["A", "B"]


def experiment(n=60, seed=3):
    """Invented measurements: concentrations, and the rate with an error of at most 0.01."""
    rnd = random.Random(seed)
    data, rate = [], []
    for _ in range(n):
        a, b = F(rnd.randrange(10, 200), 100), F(rnd.randrange(10, 120), 100)
        data.append((a, b))
        rate.append(F(4, 5) * a - F(3, 2) * a * b + F(rnd.randrange(-100, 101), 10000))
    return data, rate


def main() -> int:
    data, rate = experiment()
    terms = monomials(VARIABLES, 3)
    good = sparse_model_certificate(VARIABLES, terms, data, rate, F(1, 50))
    print(f"{len(good['excluded'])} excluded sets prove that no model with fewer terms fits")
    tight = sparse_model_certificate(VARIABLES, terms, data, rate, F(1, 50), claim="fits")
    tight["tolerance"] = 0.001
    missing = copy.deepcopy(good)
    missing["excluded"] = missing["excluded"][1:]
    bent = copy.deepcopy(good)
    bent["excluded"][0]["weights"][0]["weight"] = fraction_text(read_fraction(bent["excluded"][0]["weights"][0]["weight"]) + F(1, read_fraction(bent["excluded"][0]["weights"][0]["weight"]).denominator))
    GOOD = {"sparse_model_rate": good}
    BAD = {"sparse_model_tolerance": tight, "sparse_model_missing_set": missing,
           "sparse_model_weights": bent}
    results = check(list(GOOD.values()) + list(BAD.values()))
    names = list(GOOD) + [f"(should fail) {k}" for k in BAD]
    ok_all = True
    for name, res in zip(names, results):
        print(f"{name:40s} {res.verdict if res.ok else 'REFUSED: ' + str(res.error)}")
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
