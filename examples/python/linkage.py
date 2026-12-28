#!/usr/bin/env python3
"""Turn a mechanism through a whole turn of its crank, and prove what holds at every angle.

**A four-bar linkage, by hand.** The fixed pivots A = (0, 0) and D = (7, 0) are 7 apart. The crank
AB has length 1, the coupler BC and the rocker CD have length 5. The shortest and the longest link
add up to 1 + 7 = 8, less than 5 + 5 = 10, so the crank turns all around (Grashof's rule). At 0° the
crank points at D: B = (1, 0), and C = (4, 4), because both sides are 3-4-5 triangles. At 180°,
B = (−1, 0) and C = (3, 3). The transmission angle, at C, is extreme at these two angles:

    cos μ = (25 + 25 − BD²) / 50, with BD = 6 or 8: cos μ = 0.28 or −0.28, μ = 73.74° or 106.26°.

The checker proves that μ stays between 73° and 107° at every angle, and refuses 75°.

**A pump with a slider.** A crank of 50 mm moves a piston through a rod of 160 mm; the cylinder lies
15 mm beside the crank's centre. The piston stays between 108.9 and 209.5 mm from the centre, at
every angle.

**A wiper drive with two loops.** A motor turns a crank of 40 mm; a rod of 195 mm swings the left
wiper (pivot 200 mm away, lever 60 mm), and a rod of 360 mm takes the motion to the right wiper. The
wiper arms are 450 mm long. The checker proves for the whole turn that the crank never blocks, that
the transmission angle stays above 45°, that the left wiper stops before the window frame at
x = 420 mm, and that its tip stays 400 mm away from the right pivot. A lever of 38 mm instead of 60
is shorter than the crank: the mechanism blocks, and the checker says at which angle.

**Tolerances, by hand.** A crank of 50 mm and a rod of 160 mm drive a piston on a line through the
centre. The piston goes from 160 − 50 = 110 mm to 160 + 50 = 210 mm. With ±0.1 mm on the crank
and ±0.2 mm on the rod, the extremes over all such mechanisms are 110 − 0.3 and 210 + 0.3 mm.
The checker proves 109.68 to 210.32 mm for all of them at once, and refuses 210.25 mm.

Usage:
    python3 linkage.py            # build, check, print a summary
    python3 linkage.py --write    # also refresh examples/certificates/

Question: Does a four-bar linkage, a pump or a wiper drive turn all around, within its limits?
Topic: Machines and mechanical parts
"""

from __future__ import annotations

import json
import sys

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, linkage_certificate, linkage_positions


def four_bar(lowest_angle, steps: int = 180) -> dict:
    """The four-bar linkage with whole numbers; ``P`` is the middle of the coupler."""
    return linkage_certificate(
        points=[{"name": "A", "fixed": [0, 0]}, {"name": "D", "fixed": [7, 0]},
                {"name": "B", "around": "A", "at": [1, 0]}, {"name": "C", "start": [4, 4]},
                {"name": "P", "on": ["B", "C"], "at": [0.5, 0]}],
        links=[("B", "C", 5), ("C", "D", 5)], start_within=0.001, steps=steps,
        limits=[{"name": "transmission angle", "type": "angle", "points": ["B", "C", "D"],
                 "min": lowest_angle, "max": 107}])


def pump() -> dict:
    """A crank, a rod and a piston on a line that misses the centre (mm)."""
    return linkage_certificate(
        points=[{"name": "centre", "fixed": [0, 0]},
                {"name": "pin", "around": "centre", "at": [50, 0]},
                {"name": "piston", "start": [209, 15]}],
        links=[("pin", "piston", 160)], start_within=1,
        guides=[{"point": "piston", "through": [0, 15], "direction": [1, 0]}],
        limits=[{"name": "piston", "type": "position", "points": ["piston"], "direction": [1, 0],
                 "min": 108.9, "max": 209.5}])


def piston_with_tolerances(highest) -> dict:
    """A slider-crank whose crank and rod are known to 0.1 and 0.2 mm."""
    return linkage_certificate(
        points=[{"name": "centre", "fixed": [0, 0]},
                {"name": "pin", "around": "centre", "at": [50, 0], "tolerance": 0.1},
                {"name": "piston", "start": [210, 0]}],
        links=[{"from": "pin", "to": "piston", "length": 160, "tolerance": 0.2}], start_within=2,
        guides=[{"point": "piston", "through": [0, 0], "direction": [1, 0]}],
        limits=[{"name": "piston", "type": "position", "points": ["piston"], "direction": [1, 0],
                 "min": 109.68, "max": highest}])


def wiper(lever=60, steps: int = 180) -> dict:
    """A crank that swings two wipers (mm)."""
    arm = [450 / lever, 0]
    return linkage_certificate(
        points=[{"name": "motor", "fixed": [0, 0]}, {"name": "left pivot", "fixed": [200, 0]},
                {"name": "right pivot", "fixed": [560, 0]},
                {"name": "crank", "around": "motor", "at": [40, 0]},
                {"name": "left lever", "start": [205 if lever == 60 else 229, lever]},
                {"name": "right lever", "start": [565 if lever == 60 else 589, lever]},
                {"name": "left tip", "on": ["left pivot", "left lever"], "at": arm},
                {"name": "right tip", "on": ["right pivot", "right lever"], "at": arm}],
        links=[("crank", "left lever", 195), ("left lever", "left pivot", lever),
               ("left lever", "right lever", 360), ("right lever", "right pivot", lever)],
        start_within=40, steps=steps,
        limits=[{"name": "transmission angle", "type": "angle", "min": 45, "max": 135,
                 "points": ["crank", "left lever", "left pivot"]},
                {"name": "left of the window frame", "type": "position", "points": ["left tip"],
                 "direction": [1, 0], "max": 420},
                {"name": "clear of the right pivot", "type": "distance",
                 "points": ["left tip", "right pivot"], "min": 400}])


def main() -> int:
    good = {"four_bar": four_bar(73), "pump": pump(), "wiper": wiper(),
            "tolerances": piston_with_tolerances(210.32)}
    print("four-bar linkage: crank angle, middle of the coupler (its curve), end of the rocker")
    for angle, p in linkage_positions(good["four_bar"], 8):
        print(f"  {angle:5.0f}°  P = ({p['P'][0]:7.4f}, {p['P'][1]:7.4f})"
              f"  C = ({p['C'][0]:7.4f}, {p['C'][1]:7.4f})")
    for name, build in (("transmission angle of 75°", lambda: four_bar(75)),
                        ("lever of 38 mm", lambda: wiper(lever=38))):
        try:
            build()
        except ValueError as e:
            print(f"{name}, no certificate: {e}")
    blocked = wiper(lever=38, steps=0)
    del blocked["limits"]                              # the question left: does it turn at all?
    bad = {"four_bar_angle": four_bar(75, steps=0), "wiper_blocks": blocked}
    bad["tolerances_stroke"] = piston_with_tolerances(210.25)
    loose = four_bar(73)
    del loose["links"][1]                              # the rocker is left out
    bad["four_bar_loose"] = loose
    results = check(list(good.values()) + list(bad.values()))
    ok_all = True
    print()
    for name, res in zip(list(good) + list(bad), results):
        print(f"{name:16s} {res.verdict if res.ok else 'REJECTED: ' + str(res.error)}")
        ok_all &= res.ok == (name in good)
    if "--write" in sys.argv:
        out = ENGLIB_HOME / "examples" / "certificates"
        for prefix, certs in (("valid", good), ("invalid", bad)):
            for name, c in certs.items():
                path = out / f"{prefix}_linkage_{name}.json"
                path.write_text(json.dumps(c, indent=1) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
