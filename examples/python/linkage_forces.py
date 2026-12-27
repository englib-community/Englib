#!/usr/bin/env python3
"""Find the forces in the pins of a slider-crank, and prove that no angle of the crank was missed.

**One moving mass, by hand.** A crank of r = 50 mm turns at ω = 100 rad/s and drives a piston of
2 kg through a rod of l = 200 mm; crank and rod have no mass, and nothing else acts. At 0° and
at 180° the mechanism lies on one line, and the piston has the accelerations

    a = −ω² r (1 + r/l) = −500 · 1.25 = −625 m/s²  and  a = ω² r (1 − r/l) = 500 · 0.75 = 375 m/s².

So the rod pulls the piston with 2 · 625 = 1250 N at 0° and pushes it with 750 N at 180°, and at
both angles the torque of the motor is 0. The largest pin force is the one at 0°. The checker
accepts 1251 N at every angle and refuses 1249 N.

**A small air compressor.** Stroke 40 mm, rod 80 mm, 1400 to 1500 rpm, piston 0.25 kg. The gas
pushes the piston with up to 1720 N. When the delivery valve opens, the pressure overshoots for an
instant: 2250 N at 322.5°, back to 1800 N at 325°. A calculation every 5 degrees gives at most
1.67 kN in the crank pin. The true maximum is 2.13 kN, at 322.5°, between two steps. The checker
finds it: it refuses a pin good for 2 kN, and proves 2.2 kN for every angle and every speed.

Usage:
    python3 linkage_forces.py            # build, check, print a summary
    python3 linkage_forces.py --write    # also refresh examples/certificates/

Question: What must the crank pin and the motor of a compressor bear, and is a peak missed?
Topic: Machines and mechanical parts
"""

from __future__ import annotations

import copy
import json
import sys

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, linkage_forces, linkage_forces_certificate


def slider_crank(r: float, rod: float) -> dict:
    """The points, links and guide of a slider-crank, with the crank at 0° (metres)."""
    return {"points": [{"name": "O", "fixed": [0, 0]}, {"name": "A", "around": "O", "at": [r, 0]},
                       {"name": "B", "start": [r + rod, 0]}],
            "links": [("A", "B", rod)], "start_within": 0.001,
            "guides": [{"point": "B", "through": [0, 0], "direction": [1, 0]}]}


def one_mass(pin, steps: int = 72) -> dict:
    """The slider-crank with one mass, its crank pin good for ``pin`` (N)."""
    return linkage_forces_certificate(
        **slider_crank(0.05, 0.2), speed=100, unit="rad/s",
        bodies=[{"name": "crank", "points": ["O", "A"]}, {"name": "rod", "points": ["A", "B"]},
                {"name": "piston", "slides": "B", "mass": 2}],
        force_limits=[{"name": "crank pin", "type": "pin-force", "body": "rod", "point": "A",
                       "max": pin}], steps=steps)


#: Push of the gas on the piston (N) by the angle of the crank (degrees; 0 is the top position).
GAS = [(0, 1700), (8, 1100), (16, 400), (25, 0), (180, 0), (240, 120), (270, 330), (290, 640),
       (305, 1060), (315, 1450), (320, 1720), (322.5, 2250), (325, 1800), (340, 1700), (360, 1700)]


def compressor(pin, steps: int = 72) -> dict:
    """The compressor, its crank pin good for ``pin`` (N)."""
    return linkage_forces_certificate(
        **slider_crank(0.02, 0.08), speed=(1400, 1500), unit="rpm", gravity=(0, -9.81),
        bodies=[{"name": "crank", "points": ["O", "A"], "mass": 0.6, "centre": [-0.004, 0],
                 "inertia": 0.0004},
                {"name": "rod", "points": ["A", "B"], "mass": 0.16, "centre": [0.3, 0],
                 "inertia": 0.00015},
                {"name": "piston", "slides": "B", "mass": 0.25}],
        loads=[{"body": "piston", "force": [-1, 0], "table": GAS}],
        force_limits=[
            {"name": "crank pin", "type": "pin-force", "body": "rod", "point": "A", "max": pin},
            {"name": "cylinder wall", "type": "guide-force", "body": "piston", "max": 400},
            {"name": "motor", "type": "torque", "min": -5, "max": 40},
            {"name": "piston speed", "type": "speed", "point": "B", "max": 3.3}], steps=steps)


def main() -> int:
    good = {"one_mass": one_mass(1251), "compressor": compressor(2200)}
    bad = {"one_mass_pin": one_mass(1249, steps=0), "compressor_pin": compressor(2000)}
    print("one mass: crank angle, force in the crank pin, torque of the motor")
    for angle, r in linkage_forces(good["one_mass"], 12):
        print(f"  {angle:5.0f}°  {r['limits']['crank pin']:7.1f} N  {r['torque']:7.2f} N m")
    # The lowest speed is the worst: near the top, the inertia of the piston works against the gas.
    peak = lambda steps: max((r["limits"]["crank pin"], a) for a, r in linkage_forces(
        bad["compressor_pin"], steps, speed=1400))
    coarse, fine = peak(72), peak(720)
    print(f"compressor at 1400 rpm, every 5 degrees: at most {coarse[0]:.0f} N in the crank "
          f"pin, at {coarse[1]:g}°; every half degree: {fine[0]:.0f} N at {fine[1]:g}°")
    c = copy.deepcopy(good["one_mass"])
    c["bodies"][2]["mass"] = -2
    bad["negative_mass"] = c
    results = check(list(good.values()) + list(bad.values()))
    ok_all = coarse[0] < 2000 < fine[0]
    print()
    for name, res in zip(list(good) + list(bad), results):
        print(f"{name:16s} {res.verdict if res.ok else 'REJECTED: ' + str(res.error)}")
        ok_all &= res.ok == (name in good)
    if "--write" in sys.argv:
        out = ENGLIB_HOME / "examples" / "certificates"
        for prefix, certs in (("valid", good), ("invalid", bad)):
            for name, c in certs.items():
                path = out / f"{prefix}_linkage_forces_{name}.json"
                path.write_text(json.dumps(c, indent=1) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
