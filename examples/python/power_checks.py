#!/usr/bin/env python3
"""Certify two electrical power claims. All data are invented.

1. **Distribution transformer**: 1000 kW rated, 2 kW iron and 10 kW copper losses at full load:
   at least 99% efficient at half load.
2. **Small hydro**: 50 m of gross head, 0.5 m³/s, a pipe losing 20 Q² m, 80% efficient: at least
   175 kW.

Cases:
* ``transformer``, ``hydro``: certified;
* ``transformer_lossy`` (tampered): 30 kW copper losses: refused;
* ``hydro_long_pipe`` (tampered): the pipe loses 40 Q² m: refused.

Usage:
    python3 power_checks.py            # build, check, print a summary
    python3 power_checks.py --write    # also refresh examples/certificates/

Question: How efficient is my transformer, how much power does my hydro plant give?
Topic: Electrical power and wiring
"""

from __future__ import annotations

import copy
import json
import sys

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, check, hydro_power_certificate,
                         transformer_efficiency_certificate)


def main() -> int:
    transformer = transformer_efficiency_certificate(rated=1000, iron_loss=2, copper_loss=10,
                                                     load="0.5", min_efficiency="0.99")
    hydro = hydro_power_certificate(efficiency="0.8", density=1000, gravity="9.81", flow="0.5",
                                    gross_head=50, loss_coefficient=20, min_power=175000)
    good = {"transformer": transformer, "hydro": hydro}
    bad = {}
    c = copy.deepcopy(transformer)
    c["copperLoss"] = {"num": 30, "den": 1}
    bad["transformer_lossy"] = c
    c = copy.deepcopy(hydro)
    c["lossCoefficient"] = {"num": 40, "den": 1}
    bad["hydro_long_pipe"] = c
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
                (out / f"{prefix}_power_{name}.json").write_text(json.dumps(c) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
