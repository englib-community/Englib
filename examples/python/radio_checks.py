#!/usr/bin/env python3
"""Certify four communications claims. All data are invented.

1. **Transmitter**: 10 dBW into a 15 dBi antenna through 2 dB of losses: at most 25 dBW EIRP (a
   value standing for the licence).
2. **Test range**: a 1.2 m dish at 3 cm wavelength: 100 m away is in the far field.
3. **Molecules**: a protein with diffusivity 10⁻¹⁰ m²/s covers 10 µm within 1 s.
4. **Geostationary orbit**: radius 42 164 km: one turn in at most 86 200 s.

Cases:
* ``transmitter``, ``test_range``, ``molecules``, ``geostationary``: certified;
* ``transmitter_big_dish`` (tampered): 20 dBi: refused, with the power allowed;
* ``test_range_short`` (tampered): 50 m: refused;
* ``molecules_far`` (tampered): 100 µm: refused;
* ``geostationary_fast`` (tampered): 86 000 s claimed: refused.

Usage:
    python3 radio_checks.py            # build, check, print a summary
    python3 radio_checks.py --write    # also refresh examples/certificates/

Question: Is my transmitter within its limit, am I in the far field, how long do molecules take,
    how long is my orbit?
Topic: Communications
"""

from __future__ import annotations

import copy
import json
import sys

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, check, diffusion_time_certificate, eirp_limit_certificate,
                         far_field_certificate, orbit_period_certificate)


def main() -> int:
    transmitter = eirp_limit_certificate(power=10, gain=15, losses=2, limit=25)
    test_range = far_field_certificate(size="1.2", wavelength="0.03", distance=100)
    molecules = diffusion_time_certificate(distance="0.00001", diffusivity="0.0000000001",
                                           max_time=1)
    geostationary = orbit_period_certificate(mu=398600441800000, radius=42164000,
                                             max_period=86200)
    good = {"transmitter": transmitter, "test_range": test_range, "molecules": molecules,
            "geostationary": geostationary}
    bad = {}
    c = copy.deepcopy(transmitter)
    c["gain"] = {"num": 20, "den": 1}
    bad["transmitter_big_dish"] = c
    c = copy.deepcopy(test_range)
    c["distance"] = {"num": 50, "den": 1}
    bad["test_range_short"] = c
    c = copy.deepcopy(molecules)
    c["distance"] = {"num": 1, "den": 10000}
    bad["molecules_far"] = c
    c = copy.deepcopy(geostationary)
    c["maxPeriod"] = {"num": 86000, "den": 1}
    bad["geostationary_fast"] = c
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
                (out / f"{prefix}_radio_{name}.json").write_text(json.dumps(c) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
