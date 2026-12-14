#!/usr/bin/env python3
"""Certify four manufacturing claims. All data are invented.

1. **Printed bracket**: 50 mm high, 0.2 mm layers, 12 s a layer: at most 3000 s.
2. **Turning**: cost 600 / v + 10⁻⁷ v³ per part at 200 m/min: at most 4 per part.
3. **Immersion scanner**: k₁ = 0.3, k₂ = 0.5, 193 nm, NA 1.35: prints 45 nm with at least 50 nm
   of focus.
4. **Aluminium part on a steel scale**: 100 mm, 2 K above the reference: within 3 µm.

Cases:
* ``bracket``, ``turning``, ``scanner``, ``gauge``: certified;
* ``bracket_fine`` (tampered): 0.15 mm layers: refused;
* ``turning_fast`` (tampered): 300 m/min: refused;
* ``scanner_dry`` (tampered): NA 1.2: refused;
* ``gauge_warm`` (tampered): 3 K above: refused.

Usage:
    python3 workshop_checks.py            # build, check, print a summary
    python3 workshop_checks.py --write    # also refresh examples/certificates/

Question: How long does my print take, what does a cut cost, can my scanner print this, does the
    shop temperature spoil my measurement?
Topic: Machines and mechanical parts
"""

from __future__ import annotations

import copy
import json
import sys

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, check, build_time_certificate,
                         gauge_temperature_certificate, lithography_resolution_certificate,
                         machining_cost_certificate)


def main() -> int:
    bracket = build_time_certificate(height=50, layer="0.2", time_per_layer=12, max_time=3000)
    turning = machining_cost_certificate(time_cost=600, tool_cost="0.0000001", exponent=3,
                                         speed=200, max_cost=4)
    scanner = lithography_resolution_certificate(k1="0.3", k2="0.5", wavelength=193,
                                                 aperture="1.35", feature=45, min_focus=50)
    gauge = gauge_temperature_certificate(length=100, part_expansion="0.000023",
                                          scale_expansion="0.0000115", offset=2,
                                          tolerance="0.003")
    good = {"bracket": bracket, "turning": turning, "scanner": scanner, "gauge": gauge}
    bad = {}
    c = copy.deepcopy(bracket)
    c["layer"] = {"num": 15, "den": 100}
    bad["bracket_fine"] = c
    c = copy.deepcopy(turning)
    c["speed"] = {"num": 300, "den": 1}
    bad["turning_fast"] = c
    c = copy.deepcopy(scanner)
    c["aperture"] = {"num": 12, "den": 10}
    bad["scanner_dry"] = c
    c = copy.deepcopy(gauge)
    c["offset"] = {"num": 3, "den": 1}
    bad["gauge_warm"] = c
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
                (out / f"{prefix}_workshop_{name}.json").write_text(json.dumps(c) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
