#!/usr/bin/env python3
"""Certify three electronics claims. All data are invented.

1. **Processor**: activity 0.1, 2 nF switched, 1 V, 1 GHz: at most 0.25 W.
2. **Solar cell**: 5.2 W at the maximum power point, Voc 0.68 V, Isc 9.8 A, 1000 W/m² on 0.0244 m²:
   at least 21% efficient.
3. **Pressure loop**: 24 V supply, the transmitter needs 12 V, 20 mA full scale: 0.5 kΩ of loop.

Cases:
* ``processor``, ``cell``, ``loop``: certified;
* ``processor_overvolted`` (tampered): 1.2 V: refused;
* ``cell_weak`` (tampered): 5 W: refused;
* ``loop_long`` (tampered): 0.7 kΩ: refused.

Usage:
    python3 chip_checks.py            # build, check, print a summary
    python3 chip_checks.py --write    # also refresh examples/certificates/

Question: How much power does my chip use, how efficient is my cell, can my loop drive the
    transmitter?
Topic: Electronics
"""

from __future__ import annotations

import copy
import json
import sys

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, check, loop_load_certificate, solar_efficiency_certificate,
                         switching_power_certificate)


def main() -> int:
    processor = switching_power_certificate(activity="0.1", capacitance="0.000000002", voltage=1,
                                            frequency=1000000000, max_power="0.25")
    cell = solar_efficiency_certificate(max_power="5.2", open_voltage="0.68", short_current="9.8",
                                        irradiance=1000, area="0.0244",
                                        min_efficiency="0.21")
    loop = loop_load_certificate(supply=24, min_voltage=12, full_current=20, loop="0.5")
    good = {"processor": processor, "cell": cell, "loop": loop}
    bad = {}
    c = copy.deepcopy(processor)
    c["voltage"] = {"num": 6, "den": 5}
    bad["processor_overvolted"] = c
    c = copy.deepcopy(cell)
    c["maxPower"] = {"num": 5, "den": 1}
    bad["cell_weak"] = c
    c = copy.deepcopy(loop)
    c["loop"] = {"num": 7, "den": 10}
    bad["loop_long"] = c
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
                (out / f"{prefix}_chip_{name}.json").write_text(json.dumps(c) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
