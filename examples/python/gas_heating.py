#!/usr/bin/env python3
"""Certify the heat needed to warm a flow of air, and to cool flue gas. All data are invented.

1. **Air heater**: 10 mol/s of dry air (N₂ 78.09%, O₂ 20.95%, Ar 0.96%, by moles) heated from
   300 K to 1200 K, with a pressure drop from 1 bar to 0.9 bar. Heat and entropy change.
2. **Flue gas cooler**: 5 mol/s of the products of burning methane in 10% excess air, cooled
   from 900 K to 400 K before the stack (the heat is negative: it leaves the gas).

The heat comes from ``gas_heat`` here; it could come from any program.

Cases:
* ``air_heater``, ``flue_gas_cooler``: certified;
* ``constant_cp`` (tampered): the heat with a constant heat capacity of 29.1 J/(mol·K), read at
  room temperature, about 7.5% too low: refused;
* ``below_range`` (tampered): an inlet at 150 K, below the range of the coefficients: refused.

Usage:
    python3 gas_heating.py            # build, check, print a summary
    python3 gas_heating.py --write    # also refresh examples/certificates/

Question: How much heat does a gas flow need to reach a temperature?
Topic: Steam, turbines and heat exchangers
"""

from __future__ import annotations

import copy
import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, check, gas_entropy_change, gas_heat,
                         gas_heating_certificate)

AIR = {"N2": "0.7809", "O2": "0.2095", "Ar": "0.0096"}
# CH4 + 2.2 O2 + 8.2 N2 (air with 10% excess oxygen, argon left out) gives, in moles,
# 1 CO2, 2 H2O, 0.2 O2 and 8.2 N2.
FLUE_MOLES = {"CO2": F(1), "H2O": F(2), "O2": F("0.2"), "N2": F("8.2")}
FLUE = {g: n / sum(FLUE_MOLES.values()) for g, n in FLUE_MOLES.items()}
#: Heat capacity of air at room temperature, J/(mol·K), as a naive solver would use it.
CP_ROOM = F("29.1")


def rounded(x: float, step: str) -> F:
    """``x`` rounded to a multiple of ``step``."""
    s = F(step)
    return round(F(x) / s) * s


def main() -> int:
    q = gas_heat(AIR, 10, 300, 1200)
    s = gas_entropy_change(AIR, 10, 300, 1200, 1, "0.9")
    air = gas_heating_certificate(composition=AIR, flow=10, t1=300, t2=1200,
                                  heat=rounded(q, "1"), tolerance=1, p1=1, p2="0.9",
                                  entropy=rounded(s, "0.001"), entropy_tolerance="0.001")
    qf = gas_heat(FLUE, 5, 900, 400)
    flue = gas_heating_certificate(composition=FLUE, flow=5, t1=900, t2=400,
                                   heat=rounded(qf, "1"), tolerance=1)
    good = {"air_heater": air, "flue_gas_cooler": flue}
    bad = {}
    c = copy.deepcopy(air)
    c["heat"] = {"num": int(10 * CP_ROOM * 900), "den": 1}
    bad["constant_cp"] = c
    c = copy.deepcopy(air)
    c["t1"] = {"num": 150, "den": 1}
    bad["below_range"] = c
    results = check(list(good.values()) + list(bad.values()))
    names = list(good) + [f"(refused) {k}" for k in bad]
    ok_all = True
    for name, res in zip(names, results):
        expected = not name.startswith("(refused)")
        print(f"{name:28s} {res.verdict if res.ok else 'REJECTED: ' + str(res.error)}")
        ok_all &= res.ok == expected
    if "--write" in sys.argv:
        out = ENGLIB_HOME / "examples" / "certificates"
        for prefix, certs in (("valid", good), ("invalid", bad)):
            for name, c in certs.items():
                (out / f"{prefix}_gas_heating_{name}.json").write_text(json.dumps(c) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
