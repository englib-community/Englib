#!/usr/bin/env python3
"""Certify an AC power flow: for every load in its range, the grid has exactly one operating
point near the solver's.

A small grid of four buses (per unit): bus 0 is the reference (slack), bus 1 a generator that
holds its voltage magnitude (pv), buses 2 and 3 loads whose powers are only known within ranges
(pq). Newton's method finds the voltages at the middle of the ranges. A small mismatch alone
does not show that an exact solution exists nearby, nor that it is the only one there. The
certificate (``ac-power-flow``) proves both, with the Krawczyk test, for **every** load in its
range at once: exactly one set of voltages in the box solves the power-flow equations.

It does not say that the operating point is stable, nor that the generator stays within its
reactive limits: those need other checks.

Cases:
* ``four_buses``: certified;
* ``four_buses_tight_box`` (tampered): the box shrunk to almost the guess, so it cannot hold the
  solution for every load in the range: refused;
* ``four_buses_wider_loads`` (tampered): the load ranges widened tenfold with the same box:
  refused.

Usage:
    python3 power_flow.py            # build, check, print a summary
    python3 power_flow.py --write    # also refresh examples/certificates/

Question: Does a grid have exactly one operating point near my power-flow solution, for every
load in a range?
Topic: Electrical power and wiring
"""

from __future__ import annotations

import copy
import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, power_flow_certificate

BUSES = [
    {"type": "slack", "voltage": (1, 0)},
    {"type": "pv", "active": (F(1, 2), F(1, 2)), "magnitude": (F(102, 100), F(102, 100))},
    {"type": "pq", "active": (F(-9, 10), F(-8, 10)), "reactive": (F(-3, 10), F(-1, 4))},
    {"type": "pq", "active": (F(-2, 5), F(-7, 20)), "reactive": (F(-3, 20), F(-1, 10))},
]
LINES = [  # (from, to, resistance, reactance), per unit
    (0, 1, F(1, 100), F(5, 100)),
    (0, 2, F(2, 100), F(8, 100)),
    (1, 2, F(1, 100), F(6, 100)),
    (2, 3, F(3, 200), F(7, 100)),
    (1, 3, F(2, 100), F(1, 10)),
]
SHRINK = 10 ** 6       # tampering: the box made this many times narrower
WIDER = 10             # tampering: the load ranges made this many times wider


def rat(x: F) -> dict:
    """A fraction as the certificate writes it."""
    return {"num": x.numerator, "den": x.denominator}


def frac(d: dict) -> F:
    """A fraction read back from the certificate."""
    return F(d["num"], d["den"])


def main() -> int:
    good = {"four_buses": power_flow_certificate(BUSES, LINES)}
    bad = {}
    c = copy.deepcopy(good["four_buses"])
    for b in c["buses"]:
        for key, at in (("re", 0), ("im", 1)):
            g = frac(b["guess"][at])
            lo, hi = (frac(v) for v in b[key])
            b[key] = [rat(g - (g - lo) / SHRINK), rat(g + (hi - g) / SHRINK)]
    bad["tight_box"] = c
    c = copy.deepcopy(good["four_buses"])
    for b in c["buses"]:
        if b["type"] == "pq":
            for key in ("active", "reactive"):
                lo, hi = (frac(v) for v in b[key])
                m, h = (lo + hi) / 2, (hi - lo) / 2 * WIDER
                b[key] = [rat(m - h), rat(m + h)]
    bad["wider_loads"] = c
    for b in good["four_buses"]["buses"]:
        g = [float(frac(v)) for v in b["guess"]]
        print(f"bus {b['type']:5s} voltage ≈ {g[0]:.5f} {g[1]:+.5f} j")
    results = check(list(good.values()) + list(bad.values()))
    names = list(good) + [f"(refused) four_buses_{k}" for k in bad]
    ok_all = True
    for name, res in zip(names, results):
        expected = not name.startswith("(refused)")
        print(f"{name:34s} {res.verdict if res.ok else 'REJECTED: ' + str(res.error)}")
        ok_all &= res.ok == expected
    if "--write" in sys.argv:
        out = ENGLIB_HOME / "examples" / "certificates"
        for name, c in good.items():
            (out / f"valid_power_flow_{name}.json").write_text(json.dumps(c) + "\n")
        for name, c in bad.items():
            (out / f"invalid_power_flow_four_buses_{name}.json").write_text(json.dumps(c) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
