#!/usr/bin/env python3
"""Certify three environmental biotechnology claims. All data are invented.

1. **Lagoon**: 200 mg/L in, a decay rate of 0.3 per day and 20 days of detention: at most 30 mg/L
   out (and less with any longer detention).
2. **Biosensor**: blank 0.05, slope 0.4 per mg/L, blank standard deviation 0.002, factor 3 (a
   value standing for the method that applies): 0.5 mg/L is detected.
3. **Algae pond**: 1500 µmol/m²/s at the surface, attenuation 0.8 per m: at least 100 reaches
   3 m.

Cases:
* ``lagoon``, ``biosensor``, ``pond``: certified;
* ``lagoon_short`` (tampered): 10 days: refused, with the detention needed;
* ``biosensor_trace`` (tampered): 0.01 mg/L claimed detected: refused, with the limit;
* ``pond_deep`` (tampered): 5 m: refused.

Usage:
    python3 bioprocess_checks.py            # build, check, print a summary
    python3 bioprocess_checks.py --write    # also refresh examples/certificates/

Question: Does my lagoon clean enough, does my sensor see this, does light reach my algae?
Topic: Biotechnology and health
"""

from __future__ import annotations

import copy
import json
import sys

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, check, detection_limit_certificate,
                         lagoon_outflow_certificate, light_depth_certificate)


def main() -> int:
    lagoon = lagoon_outflow_certificate(inflow=200, rate="0.3", detention=20, target=30)
    biosensor = detection_limit_certificate(blank="0.05", slope="0.4", sigma="0.002", factor=3,
                                            concentration="0.5")
    pond = light_depth_certificate(surface=1500, attenuation="0.8", depth=3, min_light=100)
    good = {"lagoon": lagoon, "biosensor": biosensor, "pond": pond}
    bad = {}
    c = copy.deepcopy(lagoon)
    c["detention"] = {"num": 10, "den": 1}
    bad["lagoon_short"] = c
    c = copy.deepcopy(biosensor)
    c["concentration"] = {"num": 1, "den": 100}
    bad["biosensor_trace"] = c
    c = copy.deepcopy(pond)
    c["depth"] = {"num": 5, "den": 1}
    bad["pond_deep"] = c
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
                (out / f"{prefix}_bioprocess_{name}.json").write_text(json.dumps(c) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
