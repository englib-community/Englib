#!/usr/bin/env python3
"""Certify four finance claims. All data are invented; not financial advice.

1. **Savings**: 10 000 at 4% a year for 10 years: at least 14 800.
2. **Forward rate**: spot 1.10, 5% at home and 3% abroad for the year: forward between 1.12 and
   1.13.
3. **Abatement**: 2 million to avoid 40 000 t of CO₂: pays at a price of 80 per tonne.
4. **Insurance pool**: 10 000 policies with a loss variance of 10⁸: variance of the average loss
   at most 10 000.

Cases:
* ``savings``, ``forward``, ``abatement``, ``pool``: certified;
* ``savings_low_rate`` (tampered): 3%: refused;
* ``forward_high_foreign`` (tampered): 6% abroad: refused;
* ``abatement_costly`` (tampered): 20 000 t: refused;
* ``pool_tight`` (tampered): at most 5 000 claimed: refused, with the policies needed.

Usage:
    python3 money_checks.py            # build, check, print a summary
    python3 money_checks.py --write    # also refresh examples/certificates/

Question: Do I reach my savings goal, what forward rate is fair, does my project pay at the
    carbon price, is my pool large enough?
Topic: Money, projects and planning
"""

from __future__ import annotations

import copy
import json
import sys

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, check, carbon_abatement_certificate,
                         forward_rate_certificate, insurance_pool_certificate,
                         savings_goal_certificate)


def main() -> int:
    savings = savings_goal_certificate(principal=10000, rate="0.04", periods=10, goal=14800)
    forward = forward_rate_certificate(spot="1.1", home_rate="0.05", foreign_rate="0.03",
                                       low="1.12", high="1.13")
    abatement = carbon_abatement_certificate(cost=2000000, tonnes=40000, price=80)
    pool = insurance_pool_certificate(variance=100000000, policies=10000, max_variance=10000)
    good = {"savings": savings, "forward": forward, "abatement": abatement, "pool": pool}
    bad = {}
    c = copy.deepcopy(savings)
    c["rate"] = {"num": 3, "den": 100}
    bad["savings_low_rate"] = c
    c = copy.deepcopy(forward)
    c["foreignRate"] = {"num": 6, "den": 100}
    bad["forward_high_foreign"] = c
    c = copy.deepcopy(abatement)
    c["tonnes"] = {"num": 20000, "den": 1}
    bad["abatement_costly"] = c
    c = copy.deepcopy(pool)
    c["maxVariance"] = {"num": 5000, "den": 1}
    bad["pool_tight"] = c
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
                (out / f"{prefix}_money_{name}.json").write_text(json.dumps(c) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
