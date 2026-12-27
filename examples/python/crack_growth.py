#!/usr/bin/env python3
"""How many load cycles before a crack becomes dangerous? A number for every value in range.

**A crack in a wide plate, by hand.** A steel plate has a central crack of half length 0.1 mm,
and breaks at 2.5 mm; the stress range is 950 MPa. The growth in one cycle is 10⁻¹¹ ΔK³ m, with ΔK
in MPa √m and ΔK = ΔS √(π a). The integral has a closed form for the exponent 3 (sizes in m):

    N = 2 (1/√a₀ − 1/√a₁) / (C ΔS³ π^1.5) = 2 (100 − 20) / (10⁻¹¹ · 950³ · 5.5683) = 3351 cycles.

(D. Roylance, *Fatigue*, MIT course 3.11, 2001, problem 6:
https://web.mit.edu/course/3/3.11/www/modules/fatigue.pdf.) The checker proves 3300 cycles, for
the crack itself, cycle after cycle, and not only for the integral.

**An edge crack in a strip**, with ranges for what is not known: width 98 to 102 mm, stress range
70 to 80 MPa, the constant within a factor of 2, first crack up to 2 mm. The geometry factor is a
table against a/W, joined by straight lines (values rounded up for this example). The greatest
stress is 90 MPa and the toughness 60 MPa √m. Results:

* accepted: 600 000 cycles before the crack reaches 25 mm;
* not proved: 1 200 000 cycles, with the number that is;
* refused: a critical size of 50 mm: the strip would break before.

All data are invented, except those of problem 6.

Usage:
    python3 crack_growth.py            # build, check, print a summary
    python3 crack_growth.py --write    # also refresh examples/certificates/

Question: How many load cycles before a crack in my part becomes dangerous?
Topic: Machines and mechanical parts
"""

from __future__ import annotations

import json
import math
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, check, crack_growth_certificate, crack_growth_cycles, inp,
                         table)

#: Sizes in m, stresses in MPa, C in m per cycle for ΔK in MPa √m.
PLATE = dict(stress_range=950, constant=F(1, 10 ** 11), exponent=3, first_size=F(1, 10_000),
             critical_size=F(25, 10_000))
#: The geometry factor of an edge crack against a/W.
EDGE = [(0, F(112, 100)), (F(1, 10), F(120, 100)), (F(2, 10), F(138, 100)), (F(3, 10), F(167, 100)),
        (F(4, 10), F(212, 100)), (F(5, 10), F(284, 100)), (F(6, 10), F(404, 100))]
STRIP = dict(stress_range=(70, 80), constant=(F(3, 10 ** 12), F(6, 10 ** 12)), exponent=3,
             first_size=(F(1, 1000), F(2, 1000)))
WIDTH = ("W", F(98, 1000), F(102, 1000))


def strip(cycles, critical_size=F(25, 1000)):
    return crack_growth_certificate(
        table(inp(0) / inp(1), EDGE), inputs=[WIDTH], cycles=cycles, critical_size=critical_size,
        max_stress=(80, 90), toughness=60, name="edge crack in a strip", **STRIP)


GOOD = {"plate": crack_growth_certificate(1, cycles=3300, name="central crack in a wide plate",
                                          **PLATE),
        "strip": strip(600_000)}
BAD = {"plate_3400": crack_growth_certificate(1, cycles=3400, **PLATE),
       "strip_1200000": strip(1_200_000), "strip_50_mm": strip(600_000, F(50, 1000))}


def main() -> int:
    by_hand = 2 * (100 - 20) / (1e-11 * 950 ** 3 * math.pi ** 1.5)
    print(f"plate: {by_hand:.1f} cycles by hand, "
          f"{crack_growth_cycles(1, **{k: float(v) for k, v in PLATE.items()}):.1f} by integration")
    worst = crack_growth_cycles(table(inp(0) / inp(1), EDGE), stress_range=80, constant=6e-12,
                                exponent=3, first_size=2e-3, critical_size=25e-3, inputs=[0.098])
    print(f"strip: {worst:.0f} cycles by integration, at the worst end of each range")
    results = check(list(GOOD.values()) + list(BAD.values()))
    ok_all = True
    for name, res in zip(list(GOOD) + [f"(refused) {k}" for k in BAD], results):
        print(f"{name:28s} {res.raw['summary'][:150] if res.ok else 'REFUSED: ' + str(res.error)}")
        ok_all &= res.ok != name.startswith("(refused)")
    if "--write" in sys.argv:
        out = ENGLIB_HOME / "examples" / "certificates"
        for prefix, certs in (("valid", GOOD), ("invalid", BAD)):
            for name, c in certs.items():
                (out / f"{prefix}_crack_growth_{name}.json").write_text(json.dumps(c) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
