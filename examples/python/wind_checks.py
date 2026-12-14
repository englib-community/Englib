#!/usr/bin/env python3
"""Certify a wind power claim. All data are invented.

1. **Rotor**: 80 m across (5026.5 m²), air of 1.225 kg/m³, 12 m/s of wind: a 3 MW rating is not
   above the Betz limit.

Cases:
* ``rotor``: certified;
* ``rotor_overrated`` (tampered): 3.5 MW: refused.

Usage:
    python3 wind_checks.py            # build, check, print a summary
    python3 wind_checks.py --write    # also refresh examples/certificates/

Question: Is the power claimed for my rotor possible at all?
Topic: Steam, turbines and heat exchangers
"""

from __future__ import annotations

import copy
import json
import sys

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, check, betz_limit_certificate)


def main() -> int:
    rotor = betz_limit_certificate(density="1.225", area="5026.5", wind=12, power=3000000)
    good = {"rotor": rotor}
    bad = {}
    c = copy.deepcopy(rotor)
    c["power"] = {"num": 3500000, "den": 1}
    bad["rotor_overrated"] = c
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
                (out / f"{prefix}_wind_{name}.json").write_text(json.dumps(c) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
