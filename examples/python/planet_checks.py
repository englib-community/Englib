#!/usr/bin/env python3
"""Certify four environmental claims. All data are invented, except the constants, which carry
their source in the certificate's data.

1. **Generator**: 1000 kg of diesel at 86% carbon: at most 3200 kg of CO₂ (molar masses
   44.01 and 12.011 g/mol).
2. **Earth without greenhouse**: 1361 W/m² of sunlight, albedo 0.3, emissivity 1: at most 255 K
   (σ = 5.670374419 × 10⁻⁸ W/m²/K⁴, the CODATA value).
3. **River**: deoxygenation 0.23/d, reaeration 0.4/d, 20 mg/L of demand, 1 mg/L of deficit at
   the outfall: at most 5.5 mg/L of deficit two days downstream.
4. **Recycling**: 100 t of new material with 60% recovered each round: at most 250 t of use in
   total.

Cases:
* ``generator``, ``earth``, ``river``, ``recycling``: certified;
* ``generator_more_fuel`` (tampered): 1100 kg: refused, with the fuel allowed;
* ``earth_darker`` (tampered): albedo 0.25: refused;
* ``river_strong_waste`` (tampered): 25 mg/L of demand: refused;
* ``recycling_optimistic`` (tampered): 70% recovered: refused.

Usage:
    python3 planet_checks.py            # build, check, print a summary
    python3 planet_checks.py --write    # also refresh examples/certificates/

Question: How much CO₂ does my fuel make, how warm is a planet, how low does oxygen fall in my
    river, how much can recycling give?
Topic: Environment and waste
"""

from __future__ import annotations

import copy
import json
import sys

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, check, fuel_co2_certificate, oxygen_sag_certificate,
                         planet_temperature_certificate, recycling_cap_certificate)


def main() -> int:
    generator = fuel_co2_certificate(fuel=1000, carbon_share="0.86", co2_molar="44.01",
                                     carbon_molar="12.011", cap=3200)
    earth = planet_temperature_certificate(solar=1361, albedo="0.3", emissivity=1,
                                           sigma="0.00000005670374419", max_temperature=255)
    river = oxygen_sag_certificate(deoxygenation="0.23", reaeration="0.4", demand=20,
                                   initial_deficit=1, time=2, max_deficit="5.5")
    recycling = recycling_cap_certificate(virgin=100, recovered="0.6", max_total=250)
    good = {"generator": generator, "earth": earth, "river": river, "recycling": recycling}
    bad = {}
    c = copy.deepcopy(generator)
    c["fuel"] = {"num": 1100, "den": 1}
    bad["generator_more_fuel"] = c
    c = copy.deepcopy(earth)
    c["albedo"] = {"num": 1, "den": 4}
    bad["earth_darker"] = c
    c = copy.deepcopy(river)
    c["demand"] = {"num": 25, "den": 1}
    bad["river_strong_waste"] = c
    c = copy.deepcopy(recycling)
    c["recovered"] = {"num": 7, "den": 10}
    bad["recycling_optimistic"] = c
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
                (out / f"{prefix}_planet_{name}.json").write_text(json.dumps(c) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
