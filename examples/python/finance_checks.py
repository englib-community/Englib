#!/usr/bin/env python3
"""Certify three financial claims. All data are invented; not financial advice.

1. **Bond**: a coupon of 50 a year on a face value of 1000 for 10 years, at a yield of 6%, is
   worth at least 926 (and more at any lower yield).
2. **Bank capital**: a capital of 30 against exposures of 500, 300, 200 and 100 with risk
   weights 0, 20%, 50% and 100% is at least 8% of the risk-weighted assets (weights and
   minimum standing for the values of the prudential rules that apply).
3. **Endowment**: a fund earning 5% a year and spending 4% of its value keeps its value.

Cases:
* ``bond``, ``bank``, ``endowment``: certified;
* ``bond_7_percent`` (tampered): a yield of 7%: refused;
* ``bank_low_capital`` (tampered): a capital of 20: refused, with the capital missing;
* ``endowment_5_percent`` (tampered): spending 5%: refused, with the most that can be spent.

Usage:
    python3 finance_checks.py            # build, check, print a summary
    python3 finance_checks.py --write    # also refresh examples/certificates/

Question: What is my bond worth, does my bank hold enough capital, can my fund spend this much?
Topic: Money, projects and planning
"""

from __future__ import annotations

import copy
import json
import sys

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, bond_price_certificate, capital_ratio_certificate, check,
                         endowment_spending_certificate)


def main() -> int:
    bond = bond_price_certificate(coupon=50, face=1000, yield_="0.06", years=10, min_price=926)
    bank = capital_ratio_certificate(capital=30, exposures=[500, 300, 200, 100],
                                     weights=[0, "0.2", "0.5", 1], minimum="0.08")
    fund = endowment_spending_certificate(growth="0.05", spending="0.04")
    good = {"bond": bond, "bank": bank, "endowment": fund}
    bad = {}
    c = copy.deepcopy(bond)
    c["yield"] = {"num": 7, "den": 100}
    bad["bond_7_percent"] = c
    c = copy.deepcopy(bank)
    c["capital"] = {"num": 20, "den": 1}
    bad["bank_low_capital"] = c
    c = copy.deepcopy(fund)
    c["spending"] = {"num": 5, "den": 100}
    bad["endowment_5_percent"] = c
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
                (out / f"{prefix}_finance_{name}.json").write_text(json.dumps(c) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
