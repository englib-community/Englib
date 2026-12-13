#!/usr/bin/env python3
"""Certify the net power and efficiency of a steam power plant. All data are invented.

500 kg/s of water run around a steam cycle: steam at 6.9 MPa and 290 °C (typical of a
pressurised water reactor) expands in the turbine down to a condenser at 40 °C, leaving 80 %
steam; the pump sends the water back to the boiler at 41 °C. The certificate (``rankine-cycle``)
proves, with the water and steam values of IAPWS-IF97, that the net power is at least
``MIN_POWER`` and the efficiency (net power over the heat given to the water) at least
``MIN_EFFICIENCY``, and that the turbine and the pump obey the second law. The checker reports
the power and efficiency it can prove.

Cases:
* ``plant``: certified;
* ``plant_too_dry_claim`` (tampered): 60 % steam at the turbine outlet: the entropy would fall,
  refused;
* ``plant_cold_feed`` (tampered): the pump would give back water at 40 °C, as cold as it came:
  an ideal pump, which the check cannot tell from an impossible one: refused;
* ``plant_more_power`` (tampered): 400 MW claimed: refused, with the power that can be proved.

Usage:
    python3 rankine_cycle.py            # build, check, print a summary
    python3 rankine_cycle.py --write    # also refresh examples/certificates/

Question: What net power and efficiency does my steam cycle give, at least?
Topic: Steam, turbines and heat exchangers
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, rankine_cycle_certificate

PRESSURE = F("6.9")             # MPa
STEAM = F("563.15")             # K (290 °C)
CONDENSER = F("313.15")         # K (40 °C)
FEED = F("314.15")              # K (41 °C) after the pump
DRYNESS = F("0.8")
FLOW = 500                      # kg/s
MIN_POWER = 340_000             # kW
MIN_EFFICIENCY = F("0.26")


def plant(dryness=DRYNESS, feed=FEED, power=MIN_POWER):
    """The cycle, with what it claims."""
    return rankine_cycle_certificate(pressure=PRESSURE, steam_temperature=STEAM,
                                     condenser_temperature=CONDENSER, dryness=dryness,
                                     feed_temperature=feed, flow=FLOW, min_power=power,
                                     min_efficiency=MIN_EFFICIENCY)


GOOD = {"plant": plant()}
BAD = {"plant_too_dry_claim": plant(dryness=F("0.6")), "plant_cold_feed": plant(feed=CONDENSER),
       "plant_more_power": plant(power=400_000)}


def main() -> int:
    results = check(list(GOOD.values()) + list(BAD.values()))
    names = list(GOOD) + [f"(refused) {k}" for k in BAD]
    ok_all = True
    for name, res in zip(names, results):
        expected = not name.startswith("(refused)")
        print(f"{name:30s} {res.verdict if res.ok else 'REJECTED: ' + str(res.error)}")
        ok_all &= res.ok == expected
    if "--write" in sys.argv:
        out = ENGLIB_HOME / "examples" / "certificates"
        for prefix, certs in (("valid", GOOD), ("invalid", BAD)):
            for name, c in certs.items():
                (out / f"{prefix}_rankine_{name}.json").write_text(json.dumps(c) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
