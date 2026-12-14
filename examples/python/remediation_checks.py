#!/usr/bin/env python3
"""Certify four environmental biotechnology claims. All data are invented, for illustration only.

1. **Wetland**: 30 mg/L in, rate 0.1 m/day, 5000 m², 500 m³/day: at most 12 mg/L out.
2. **Biosorbent**: capacity 100 mg/g, affinity 0.05 L/mg, at 50 mg/L: at least 70 mg/g.
3. **Fruit fly release**: 9000 sterile males per 1000 wild: at most 10% fertile matings.
4. **Odour biofilter**: 100 m³ of bed, 2 m³/s, 0.05 g/m³: at least 45 s and at most
   0.0012 g/(m³·s).

Cases:
* ``wetland``, ``sorbent``, ``release``, ``biofilter``: certified;
* ``wetland_small`` (tampered): 4000 m²: refused;
* ``sorbent_dilute`` (tampered): 40 mg/L: refused;
* ``release_short`` (tampered): 8000 sterile males: refused;
* ``biofilter_overloaded`` (tampered): 2.5 m³/s: refused.

Usage:
    python3 remediation_checks.py            # build, check, print a summary
    python3 remediation_checks.py --write    # also refresh examples/certificates/

Question: Is my wetland large enough, how much does my sorbent hold, is my release large enough,
    is my biofilter overloaded?
Topic: Environment and waste
"""

from __future__ import annotations

import copy
import json
import sys

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, check, biofilter_load_certificate,
                         langmuir_uptake_certificate, sterile_release_certificate,
                         wetland_outflow_certificate)


def main() -> int:
    wetland = wetland_outflow_certificate(inflow=30, rate="0.1", area=5000, flow=500,
                                          max_outflow=12)
    sorbent = langmuir_uptake_certificate(capacity=100, affinity="0.05", concentration=50,
                                          min_uptake=70)
    release = sterile_release_certificate(wild=1000, sterile=9000, max_fertile="0.1")
    biofilter = biofilter_load_certificate(bed=100, flow=2, inlet="0.05", min_residence=45,
                                           max_loading="0.0012")
    good = {"wetland": wetland, "sorbent": sorbent, "release": release, "biofilter": biofilter}
    bad = {}
    c = copy.deepcopy(wetland)
    c["area"] = {"num": 4000, "den": 1}
    bad["wetland_small"] = c
    c = copy.deepcopy(sorbent)
    c["concentration"] = {"num": 40, "den": 1}
    bad["sorbent_dilute"] = c
    c = copy.deepcopy(release)
    c["sterile"] = {"num": 8000, "den": 1}
    bad["release_short"] = c
    c = copy.deepcopy(biofilter)
    c["flow"] = {"num": 5, "den": 2}
    bad["biofilter_overloaded"] = c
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
                (out / f"{prefix}_remediation_{name}.json").write_text(json.dumps(c) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
