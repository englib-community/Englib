#!/usr/bin/env python3
"""Certify four manufacturing claims. All data are invented.

1. **Casting**: 0.01 m³ with 0.4 m² of cooling area, riser 0.004 m³ with 0.12 m²: the riser's
   modulus is at least 1.2 times the casting's (a factor standing for the foundry's method).
2. **Ordering**: 12 000 units a year, 50 per order, 2 per unit and year to hold, 800 at a time:
   at most 1600 a year.
3. **Press line**: availability 90%, performance 95%, quality 99%: OEE at least 84%.
4. **Pallet**: 6 boxes of 150 N, compression strength 4000 N, safety factor 5: the bottom box
   holds.

Cases:
* ``casting``, ``ordering``, ``press``, ``pallet``: certified;
* ``casting_thin_riser`` (tampered): riser area 0.15 m²: refused;
* ``ordering_small_batches`` (tampered): 300 at a time: refused, with the best quantity;
* ``press_scrap`` (tampered): quality 95%: refused;
* ``pallet_heavy`` (tampered): 170 N boxes: refused, with the boxes allowed.

Usage:
    python3 factory_checks.py            # build, check, print a summary
    python3 factory_checks.py --write    # also refresh examples/certificates/

Question: Does my riser feed the casting, what does my ordering cost, how effective is my line,
    can I stack these boxes?
Topic: Machines and mechanical parts
"""

from __future__ import annotations

import copy
import json
import sys

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, check, box_stack_certificate, casting_riser_certificate,
                         equipment_effectiveness_certificate, order_cost_certificate)


def main() -> int:
    casting = casting_riser_certificate(casting_volume="0.01", casting_area="0.4",
                                        riser_volume="0.004", riser_area="0.12", factor="1.2")
    ordering = order_cost_certificate(demand=12000, order_cost=50, holding_cost=2, quantity=800,
                                      max_cost=1600)
    press = equipment_effectiveness_certificate(availability="0.9", performance="0.95",
                                                quality="0.99", min_oee="0.84")
    pallet = box_stack_certificate(boxes=6, weight=150, strength=4000, safety=5)
    good = {"casting": casting, "ordering": ordering, "press": press, "pallet": pallet}
    bad = {}
    c = copy.deepcopy(casting)
    c["riserArea"] = {"num": 15, "den": 100}
    bad["casting_thin_riser"] = c
    c = copy.deepcopy(ordering)
    c["quantity"] = {"num": 300, "den": 1}
    bad["ordering_small_batches"] = c
    c = copy.deepcopy(press)
    c["quality"] = {"num": 95, "den": 100}
    bad["press_scrap"] = c
    c = copy.deepcopy(pallet)
    c["weight"] = {"num": 170, "den": 1}
    bad["pallet_heavy"] = c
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
                (out / f"{prefix}_factory_{name}.json").write_text(json.dumps(c) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
