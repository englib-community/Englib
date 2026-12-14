#!/usr/bin/env python3
"""Certify four finance claims. All data are invented.

1. **Deposit**: 5% nominal with 2% inflation: at least 2.9% real.
2. **Fund**: 60% in an asset of volatility 20%, 40% in one of 10%, correlation 0.3: at most 14%.
3. **Loan**: probability of default 2%, 45% lost, 1 000 000 exposed: expected loss at most 10 000.
4. **Two years**: +10% then −5%: at least +4% together.

Cases:
* ``deposit``, ``fund``, ``loan``, ``two_years``: certified;
* ``deposit_inflation`` (tampered): 3% inflation: refused;
* ``fund_correlated`` (tampered): correlation 0.9: refused;
* ``loan_risky`` (tampered): 2.5% default: refused;
* ``two_years_worse`` (tampered): −6% in the second year: refused.

Usage:
    python3 rate_checks.py            # build, check, print a summary
    python3 rate_checks.py --write    # also refresh examples/certificates/

Question: What do I really earn, how risky is my fund, what will my loan cost in losses, what did
    two years give?
Topic: Money, projects and planning
"""

from __future__ import annotations

import copy
import json
import sys

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, check, compound_return_certificate,
                         expected_loss_certificate, portfolio_risk_certificate,
                         real_rate_certificate)


def main() -> int:
    deposit = real_rate_certificate(nominal="0.05", inflation="0.02", min_real="0.029")
    fund = portfolio_risk_certificate(weight="0.6", vol1="0.2", vol2="0.1", correlation="0.3",
                                      max_vol="0.14")
    loan = expected_loss_certificate(probability="0.02", loss_given_default="0.45",
                                     exposure=1000000, max_loss=10000)
    two_years = compound_return_certificate(first="0.1", second="-0.05", min_return="0.04")
    good = {"deposit": deposit, "fund": fund, "loan": loan, "two_years": two_years}
    bad = {}
    c = copy.deepcopy(deposit)
    c["inflation"] = {"num": 3, "den": 100}
    bad["deposit_inflation"] = c
    c = copy.deepcopy(fund)
    c["correlation"] = {"num": 9, "den": 10}
    bad["fund_correlated"] = c
    c = copy.deepcopy(loan)
    c["probability"] = {"num": 25, "den": 1000}
    bad["loan_risky"] = c
    c = copy.deepcopy(two_years)
    c["second"] = {"num": -6, "den": 100}
    bad["two_years_worse"] = c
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
                (out / f"{prefix}_rate_{name}.json").write_text(json.dumps(c) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
