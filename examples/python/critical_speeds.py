#!/usr/bin/env python3
"""Find every critical speed of a rotor, and prove that a range of speeds has none.

**A disc in the middle of a shaft, by hand** (a Jeffcott rotor that can also tilt). The disc has a
mass of 25 kg; the shaft holds its centre with 1 000 000 N/m. Its tilt is held with 30 000 N m/rad;
its moment of inertia is 1 kg m² for the tilt and 2 kg m² for the spin (a thin disc: twice as
much). In the middle of the shaft, displacement and tilt do not mix. So:

* the displacement is critical at Ω = √(1 000 000 / 25) = 200 rad/s, forward and backward;
* the tilt at the forward whirl frequency Ω needs 30 000 = Ω² (1 − 2): never. The disc stiffens
  faster than the speed grows;
* the tilt at the backward one needs 30 000 = Ω² (1 + 2): Ω = 100 rad/s.

The checker finds the same: one forward critical speed up to 1000 rad/s, two backward ones.

**An overhung fan.** A shaft (50 mm, bending stiffness 64 000 N m²) turns in two bearings 0.6 m
apart. It carries a fan wheel of 40 kg on an end that sticks out by 0.25 m. The bearings are known
only to have between 30 and 60 MN/m. At rest, the fan vibrates at about 2240 to 2330 per minute, so
2240 rpm looks like a speed to avoid. But the turning wheel stiffens the forward whirl: the critical
speeds are near 1900 rpm (backward) and 2800 to 3030 rpm (forward). The checker proves that from
2000 to 2700 rpm there is none, for every stiffness of the bearings, and refuses 2000 to 3000 rpm.

Usage:
    python3 critical_speeds.py            # build, check, print a summary
    python3 critical_speeds.py --write    # also refresh examples/certificates/

Question: Which speeds must a fan on an overhung shaft avoid, and is one missed?
Topic: Vibration
"""

from __future__ import annotations

import copy
import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (
    ENGLIB_HOME,
    check,
    critical_speeds,
    critical_speeds_certificate,
    whirl_frequencies,
)

# --- A disc in the middle of a shaft: displacement [m], tilt [rad] --------------------------------

DISC = ([[25, 0], [0, 1]], [[0, 0], [0, 2]], [[1_000_000, 0], [0, 30_000]])

# --- An overhung fan: displacement and slope at bearing A, bearing B and the wheel ----------------

BENDING = F(64_000)                    # E I [N m²]
PER_METRE = F(154, 10)                 # mass of the shaft [kg/m]
LENGTHS = (F(6, 10), F(1, 4))          # between the bearings, and beyond [m]
WHEEL, TILT, SPIN = 40, F(64, 100), F(125, 100)      # [kg], [kg m²], [kg m²]
SOFT, STIFF = 30_000_000, 60_000_000   # bearings [N/m]


def fan():
    """Mass, gyroscopic and stiffness matrices of the fan, without its bearings (beam elements)."""
    n = 6
    M, G, K = ([[F(0)] * n for _ in range(n)] for _ in range(3))
    for e, a in enumerate(LENGTHS):
        k = [[12, 6 * a, -12, 6 * a], [6 * a, 4 * a * a, -6 * a, 2 * a * a],
             [-12, -6 * a, 12, -6 * a], [6 * a, 2 * a * a, -6 * a, 4 * a * a]]
        m = [[156, 22 * a, 54, -13 * a], [22 * a, 4 * a * a, 13 * a, -3 * a * a],
             [54, 13 * a, 156, -22 * a], [-13 * a, -3 * a * a, -22 * a, 4 * a * a]]
        for i in range(4):
            for j in range(4):
                K[2 * e + i][2 * e + j] += BENDING / a ** 3 * k[i][j]
                M[2 * e + i][2 * e + j] += PER_METRE * a / 420 * m[i][j]
    M[4][4] += WHEEL
    M[5][5] += TILT
    G[5][5] += SPIN
    return M, G, K


def bearing(coordinate: int, n: int = 6) -> list[list[int]]:
    """A spring of 1 N/m from one coordinate to the ground."""
    return [[int(i == j == coordinate) for j in range(n)] for i in range(n)]


FAN = fan()
BEARINGS = [{"name": "bearing A", "lo": SOFT, "hi": STIFF, "K": bearing(0)},
            {"name": "bearing B", "lo": SOFT, "hi": STIFF, "K": bearing(2)}]


def fan_certificate(claims) -> dict:
    """A certificate about the fan, for every stiffness of its bearings."""
    return critical_speeds_certificate(*FAN, claims, uncertain=BEARINGS)


def with_bearings(k: float) -> list[list[F]]:
    """The stiffness of the fan with both bearings at ``k``."""
    return [[x + (k if i == j and i in (0, 2) else 0) for j, x in enumerate(row)]
            for i, row in enumerate(FAN[2])]


def main() -> int:
    M, G, _ = FAN
    print("fan, whirl frequencies per minute (bearings 45 MN/m)")
    for speed in range(0, 4001, 1000):
        w = whirl_frequencies(M, G, with_bearings(45e6), speed)
        print(f"  {speed:5d} rpm: backward {w['backward'][0]:6.0f}, forward {w['forward'][0]:6.0f}")
    for k in (SOFT, STIFF):
        c = {w: critical_speeds(M, G, with_bearings(k), 6000, w) for w in ("backward", "forward")}
        print(f"  bearings {k / 1e6:.0f} MN/m: critical speeds "
              + ", ".join(f"{w} {', '.join(f'{x:.0f}' for x in v)} rpm" for w, v in c.items()))

    clear = lambda a, b: [{"whirl": w, "clear": [a, b]} for w in ("forward", "backward")]
    good = {
        "disc_all": critical_speeds_certificate(
            *DISC, [{"whirl": "forward", "upTo": 1000}, {"whirl": "backward", "upTo": 1000}],
            unit="rad/s"),
        "fan_clear": fan_certificate(clear(2000, 2700)),
        "fan_all": fan_certificate([{"whirl": w, "upTo": 6000} for w in ("forward", "backward")]),
    }
    bad = {}
    try:
        fan_certificate(clear(2000, 3000))
    except ValueError as e:
        print(f"\n2000 to 3000 rpm, no certificate: {e}")
    c = copy.deepcopy(good["fan_clear"])
    c["claims"][0]["clear"] = [2000, 3000]
    bad["fan_too_wide"] = c
    c = copy.deepcopy(good["disc_all"])
    del c["claims"][1]["critical"][0]                     # the backward tilt, at 100 rad/s
    bad["disc_one_missed"] = c
    c = copy.deepcopy(good["disc_all"])
    c["planes"] = "different"                             # G must then be skew
    bad["disc_not_skew"] = c
    results = check(list(good.values()) + list(bad.values()))
    ok_all = True
    print()
    for name, res in zip(list(good) + list(bad), results):
        print(f"{name:18s} {res.verdict if res.ok else 'REJECTED: ' + str(res.error)}")
        ok_all &= res.ok == (name in good)
    if "--write" in sys.argv:
        out = ENGLIB_HOME / "examples" / "certificates"
        for prefix, certs in (("valid", good), ("invalid", bad)):
            for name, c in certs.items():
                path = out / f"{prefix}_critical_speeds_{name}.json"
                path.write_text(json.dumps(c, indent=1) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
