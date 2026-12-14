#!/usr/bin/env python3
"""Certify compliance with three transcribed regulations. All data are invented.

1. **City air**: PM10 above 50 µg/m³ on 30 days of the year: within the EU limit value to be
   attained by 11 December 2026 (35 days allowed), Directive (EU) 2024/2881.
2. **Street NO2**: a yearly mean of 25 µg/m³: within the 2026 limit value (40), not the 2030 one
   (20).
3. **Tap water**: 40 mg/L of nitrate, 0.2 mg/L of nitrite and 8 µg/L of lead on 14 December 2026:
   within Directive (EU) 2020/2184, including `[nitrate]/50 + [nitrite]/3 ≤ 1`.
4. **Workshop**: 4 h at 90 dBA and 2 h at 95 dBA: a combined dose of exactly 1 under
   29 CFR 1910.95 (US).

Cases:
* ``city_pm10``, ``street_no2``, ``tap``, ``workshop``: certified;
* ``city_pm10_36_days`` (tampered): 36 days above 50 µg/m³: refused;
* ``street_no2_2030`` (tampered): the same mean against the 2030 limit value: refused;
* ``tap_combined`` (tampered): 45 mg/L of nitrate and 0.4 mg/L of nitrite, each below its own
  value but 1.03 combined: refused;
* ``tap_2036`` (tampered): the same lead on 1 February 2036, when 5 µg/L applies: refused;
* ``workshop_96`` (tampered): 2 h at 96 dBA, read at the 97 dBA row (3 h): refused, conservatively;
* ``workshop_118`` (tampered): 118 dBA, above Table G-16: refused.

Usage:
    python3 regulation_checks.py            # build, check, print a summary
    python3 regulation_checks.py --write    # also refresh examples/certificates/

Question: Does my city's air, my tap water or my workshop's noise comply with the law?
Topic: Several fields at once
"""

from __future__ import annotations

import copy
import json
import sys

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, air_quality_certificate, check,
                         drinking_water_certificate, noise_dose_certificate)


def main() -> int:
    city = air_quality_certificate(jurisdiction="EU", law="eu-2024-2881-2026", pollutant="pm10",
                                   period="day", values=[60] * 30 + [30] * 335)
    street = air_quality_certificate(jurisdiction="EU", law="eu-2024-2881-2026",
                                     pollutant="no2", period="year", values=[25])
    tap = drinking_water_certificate(jurisdiction="EU", law="eu-2020-2184", date=20261214,
                                     ex_works=False,
                                     measured={"nitrate": 40, "nitrite": "0.2", "lead": "0.008"})
    workshop = noise_dose_certificate(country="US", law="29-cfr-1910-95",
                                      periods=[(90, 4), (95, 2)])
    good = {"city_pm10": city, "street_no2": street, "tap": tap, "workshop": workshop}
    bad = {}
    bad["city_pm10_36_days"] = air_quality_certificate(
        jurisdiction="EU", law="eu-2024-2881-2026", pollutant="pm10", period="day",
        values=[60] * 36 + [30] * 329)
    c = copy.deepcopy(street)
    c["law"] = "eu-2024-2881-2030"
    bad["street_no2_2030"] = c
    bad["tap_combined"] = drinking_water_certificate(
        jurisdiction="EU", law="eu-2020-2184", date=20261214, ex_works=False,
        measured={"nitrate": 45, "nitrite": "0.4", "lead": "0.008"})
    c = copy.deepcopy(tap)
    c["date"] = 20360201
    bad["tap_2036"] = c
    bad["workshop_96"] = noise_dose_certificate(country="US", law="29-cfr-1910-95",
                                                periods=[(90, 4), (96, 2)])
    bad["workshop_118"] = noise_dose_certificate(country="US", law="29-cfr-1910-95",
                                                 periods=[(90, 4), (118, "0.1")])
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
                (out / f"{prefix}_regulation_{name}.json").write_text(json.dumps(c) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
