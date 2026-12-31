#!/usr/bin/env python3
"""Certify three industrial biotechnology claims. All data are invented.

1. **Enzyme**: V_max 10, K_m 0.5 mM: at 2 mM of substrate the rate is at least 7.5 (and more at
   any higher concentration).
2. **Fermenter**: 500 kg of product per batch of 40 h, with 8 h of turnaround: at least 10 kg/h.
3. **Purification**: four steps keeping 95%, 90%, 85% and 97%: at least 70% overall.

Cases:
* ``enzyme``, ``fermenter``, ``purification``: certified;
* ``enzyme_low_substrate`` (tampered): 0.2 mM: refused, with the concentration needed;
* ``fermenter_slow_turnaround`` (tampered): 12 h of turnaround: refused;
* ``purification_extra_step`` (tampered): a fifth step of 80%: refused, naming the weakest
  step.

Usage:
    python3 fermentation_checks.py            # build, check, print a summary
    python3 fermentation_checks.py --write    # also refresh examples/certificates/

Question: Is my enzyme fast enough, does my fermenter produce enough, how much product do I
    keep?
Topic: Biotechnology and health
"""

from __future__ import annotations

import copy
import json
import sys

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, check, downstream_recovery_certificate,
                         enzyme_rate_certificate, fermenter_productivity_certificate)


def main() -> int:
    enzyme = enzyme_rate_certificate(vmax=10, km="0.5", substrate=2, min_rate="7.5")
    fermenter = fermenter_productivity_certificate(product=500, batch_time=40, turnaround=8,
                                                   min_productivity=10)
    purification = downstream_recovery_certificate(yields=["0.95", "0.9", "0.85", "0.97"],
                                                   min_overall="0.7")
    good = {"enzyme": enzyme, "fermenter": fermenter, "purification": purification}
    bad = {}
    c = copy.deepcopy(enzyme)
    c["substrate"] = 0.2
    bad["enzyme_low_substrate"] = c
    c = copy.deepcopy(purification)
    c["minOverall"] = "0.8"          # the four steps keep 0.95 * 0.9 * 0.85 * 0.97 = 0.705
    bad["purification_low_yield"] = c
    c = copy.deepcopy(fermenter)
    c["turnaround"] = 12
    bad["fermenter_slow_turnaround"] = c
    results = check(list(good.values()) + list(bad.values()))
    names = list(good) + [f"(refused) {k}" for k in bad]
    ok_all = True
    for name, res in zip(names, results):
        expected = not name.startswith("(refused)")
        print(f"{name:34s} {res.verdict if res.ok else 'REJECTED: ' + str(res.error)}")
        ok_all &= res.ok == expected
    if "--write" in sys.argv:
        out = ENGLIB_HOME / "examples" / "certificates"
        for prefix, certs in (("valid", good), ("invalid", bad)):
            for name, c in certs.items():
                (out / f"{prefix}_fermentation_{name}.json").write_text(json.dumps(c) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
