#!/usr/bin/env python3
"""Certify three building claims. All data are invented.

1. **Office**: 80 m², 21 luminaires of 4000 lm, utilisation 0.6, maintenance 0.8: at least 500 lux
   on average (the value asked comes from the code that applies).
2. **Tiling**: 1200 m² by 3 crews of 20 m² a day: done within 21 days.
3. **Project**: budget 1 000 000, earned 400 000, spent 420 000: forecast within 1 100 000.

Cases:
* ``office``, ``tiling``, ``project``: certified;
* ``office_dim`` (tampered): 3000 lm luminaires: refused, with the count needed;
* ``tiling_slow`` (tampered): 15 m² a day: refused, with the crews needed;
* ``project_overrun`` (tampered): spent 460 000: refused.

Usage:
    python3 site_checks.py            # build, check, print a summary
    python3 site_checks.py --write    # also refresh examples/certificates/

Question: Are there enough luminaires, will the crews finish in time, will the project stay within
    budget?
Topic: Heating, buildings and comfort
"""

from __future__ import annotations

import copy
import json
import sys

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, check, crew_duration_certificate, earned_value_certificate,
                         lighting_count_certificate)


def main() -> int:
    office = lighting_count_certificate(luminaires=21, flux=4000, utilisation="0.6",
                                        maintenance="0.8", area=80, illuminance=500)
    tiling = crew_duration_certificate(quantity=1200, crews=3, productivity=20, max_days=21)
    project = earned_value_certificate(budget=1000000, earned=400000, actual=420000,
                                       cap=1100000)
    good = {"office": office, "tiling": tiling, "project": project}
    bad = {}
    c = copy.deepcopy(office)
    c["flux"] = {"num": 3000, "den": 1}
    bad["office_dim"] = c
    c = copy.deepcopy(tiling)
    c["productivity"] = {"num": 15, "den": 1}
    bad["tiling_slow"] = c
    c = copy.deepcopy(project)
    c["actual"] = {"num": 460000, "den": 1}
    bad["project_overrun"] = c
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
                (out / f"{prefix}_site_{name}.json").write_text(json.dumps(c) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
