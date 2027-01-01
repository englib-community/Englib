#!/usr/bin/env python3
"""Certify what a Monte Carlo study says about the mean daily energy of a heat pump. All data are
invented.

The weather is drawn at random 2000 times and a small model gives the energy used in that day,
which the pump's power limit keeps between 0 and 48 kWh.

1. **Upper bound**: the mean daily energy is at most the certified value, at 99% confidence.
2. **Lower bound**: and at least the certified value.

Cases:
* ``upper``, ``lower``: certified;
* ``upper_tight`` (tampered): the average of the samples claimed as the upper bound: refused;
* ``few`` (tampered): the same bound from the first 20 samples only: refused.

Usage:
    python3 simulated_energy.py            # build, check, print a summary
    python3 simulated_energy.py --write    # also refresh examples/certificates/

Question: My simulation gives an average: how far can the true mean be from it?
Topic: How wrong can a computer model be?
"""

from __future__ import annotations

import copy
import json
import random
import sys
from fractions import Fraction
from pathlib import Path

from englib_cert import ENGLIB_HOME, check, sample_mean_bound_certificate


def daily_energy(rng: random.Random) -> float:
    """Energy in kWh of one day, for a random outdoor temperature and wind."""
    outdoor = rng.gauss(4.0, 5.0)
    wind = rng.uniform(0.0, 8.0)
    demand = 0.9 * max(0.0, 20.0 - outdoor) * (1.0 + 0.03 * wind)
    return round(min(48.0, max(0.0, demand)), 3)


def cases() -> dict:
    rng = random.Random(2027)
    samples = [daily_energy(rng) for _ in range(2000)]
    common = dict(samples=samples, low=0, high=48, risk="0.01")
    upper = sample_mean_bound_certificate(**common)
    lower = sample_mean_bound_certificate(**common, side="lower")
    tight = copy.deepcopy(upper)
    tight["bound"] = str(Fraction(str(round(sum(samples) / len(samples), 3))))
    few = copy.deepcopy(upper)
    few["samples"] = few["samples"][:20]
    return {"upper": (upper, True), "lower": (lower, True),
            "upper_tight": (tight, False), "few": (few, False)}


def main() -> int:
    all_cases = cases()
    results = check([cert for cert, _ in all_cases.values()])
    wrong = 0
    for (name, (cert, expected)), result in zip(all_cases.items(), results):
        wrong += result.ok != expected
        print(f"{name:12} {result.verdict if result.ok else 'REFUSED: ' + str(result.error)}")
        if "--write" in sys.argv and name in ("upper", "upper_tight"):
            prefix = "valid" if expected else "invalid"
            path = ENGLIB_HOME / "examples" / "certificates" / f"{prefix}_sample_mean_bound.json"
            path.write_text(json.dumps(cert) + "\n")
    return 1 if wrong else 0


if __name__ == "__main__":
    sys.exit(main())
