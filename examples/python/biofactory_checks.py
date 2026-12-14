#!/usr/bin/env python3
"""Certify four industrial biotechnology claims. All data are invented.

1. **Lipase**: 100 units losing 1% per hour: at least 75 units after 24 h.
2. **Yeast culture**: 0.5 g/L of cells, yield 0.5, 40 g/L of glucose: can reach 20 g/L.
3. **Buffer exchange**: 100 mM of salt, sieving 1, 7 diavolumes: at most 0.1 mM left.
4. **Protein A column**: 10 L of resin at 40 g/L, loaded to 80%: binds a 300 g batch.

Cases:
* ``lipase``, ``yeast``, ``exchange``, ``column``: certified;
* ``lipase_hot`` (tampered): 1.5% per hour: refused;
* ``yeast_starved`` (tampered): 35 g/L of glucose: refused;
* ``exchange_short`` (tampered): 6 diavolumes: refused;
* ``column_aged`` (tampered): 35 g/L: refused.

Usage:
    python3 biofactory_checks.py            # build, check, print a summary
    python3 biofactory_checks.py --write    # also refresh examples/certificates/

Question: How long does my enzyme last, can my culture reach its target, is my buffer exchanged,
    does my column hold the batch?
Topic: Biotechnology and health
"""

from __future__ import annotations

import copy
import json
import sys

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, check, column_capacity_certificate,
                         diafiltration_certificate, enzyme_activity_certificate,
                         yield_balance_certificate)


def main() -> int:
    lipase = enzyme_activity_certificate(initial=100, rate="0.01", time=24, min_activity=75)
    yeast = yield_balance_certificate(initial_biomass="0.5", yield_="0.5", substrate=40, target=20)
    exchange = diafiltration_certificate(initial=100, diavolumes=7, sieving=1, max_left="0.1")
    column = column_capacity_certificate(fraction="0.8", capacity=40, volume=10, product=300)
    good = {"lipase": lipase, "yeast": yeast, "exchange": exchange, "column": column}
    bad = {}
    c = copy.deepcopy(lipase)
    c["rate"] = {"num": 15, "den": 1000}
    bad["lipase_hot"] = c
    c = copy.deepcopy(yeast)
    c["substrate"] = {"num": 35, "den": 1}
    bad["yeast_starved"] = c
    c = copy.deepcopy(exchange)
    c["diavolumes"] = {"num": 6, "den": 1}
    bad["exchange_short"] = c
    c = copy.deepcopy(column)
    c["capacity"] = {"num": 35, "den": 1}
    bad["column_aged"] = c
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
                (out / f"{prefix}_biofactory_{name}.json").write_text(json.dumps(c) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
