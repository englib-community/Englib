#!/usr/bin/env python3
"""Certify the uncertainty of two measurements. All data are invented.

1. **Density of a liquid**, ``ρ = m / V``: a mass read on a balance and a volume read on a
   flask. The model is not linear, and nothing is known about correlations, so the certificate
   uses the bound valid for any correlation: ``Σ Lᵢ uᵢ``, with ``Lᵢ`` the largest slope of the
   model over the ranges.
2. **Length of a gauge block by comparison**, ``l = l_s + d``: the length of a reference block
   from its calibration certificate plus the difference measured by a comparator. The model is
   linear and the two inputs are independent, so the GUM formula holds exactly:
   ``u_c² = u(l_s)² + u(d)²``.

For a rectangular distribution of half-width ``a``, GUM (JCGM 100:2008) 4.3.7 gives
``u = a/√3``; the values below are rounded up.

Cases:
* ``density``, ``gauge_block``: certified;
* ``density_too_small`` (tampered): a smaller uncertainty claimed for the density: refused, with
  the bound that can be proved and the input that weighs most;
* ``density_independent`` (tampered): the GUM formula claimed for the density, whose model is
  not linear: refused.

Usage:
    python3 measurement_uncertainty.py            # build, check, print a summary
    python3 measurement_uncertainty.py --write    # also refresh examples/certificates/

Question: How uncertain is my measurement result, given the uncertainty of each input?
Topic: Reliability, risk and quality
"""

from __future__ import annotations

import copy
import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, inp, measurement_uncertainty_certificate

# Density: mass in g, volume in mL.
MASS = (F("102.40"), F("0.05"), F("102.30"), F("102.50"))     # estimate, u, lo, hi
VOLUME = (F("100.00"), F("0.06"), F("99.90"), F("100.10"))     # rectangular, a = 0.1 mL
# Gauge block: lengths in µm from 50 mm.
REFERENCE = (F("0.12"), F("0.025"), F("0.07"), F("0.17"))
DIFFERENCE = (F("-0.30"), F("0.012"), F("-0.33"), F("-0.27"))


def main() -> int:
    density = measurement_uncertainty_certificate(
        formula=inp(0) / inp(1),
        inputs=[("mass", *MASS), ("volume", *VOLUME)])
    block = measurement_uncertainty_certificate(
        formula=inp(0) + inp(1),
        inputs=[("reference block", *REFERENCE), ("comparator difference", *DIFFERENCE)],
        independent=True)
    good = {"density": density, "gauge_block": block}
    bad = {}
    c = copy.deepcopy(density)
    c["uncertainty"] = {"num": 1, "den": 2000}
    bad["density_too_small"] = c
    c = copy.deepcopy(density)
    c["independent"] = True
    bad["density_independent"] = c
    results = check(list(good.values()) + list(bad.values()))
    names = list(good) + [f"(refused) {k}" for k in bad]
    ok_all = True
    for name, res in zip(names, results):
        expected = not name.startswith("(refused)")
        print(f"{name:32s} {res.verdict if res.ok else 'REJECTED: ' + str(res.error)}")
        ok_all &= res.ok == expected
    if "--write" in sys.argv:
        out = ENGLIB_HOME / "examples" / "certificates"
        for prefix, certs in (("valid", good), ("invalid", bad)):
            for name, c in certs.items():
                (out / f"{prefix}_uncertainty_{name}.json").write_text(json.dumps(c) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
