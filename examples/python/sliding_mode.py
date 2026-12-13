#!/usr/bin/env python3
"""Does a positioning stage hold its target despite an unknown load?

A stage follows ``ẍ = d(t) + u``, where the load ``d`` is unknown but at most ``F = 2`` (in
units of acceleration). Sliding-mode control uses ``s = ė + λ e`` (``λ = 20``) and the command
``u = −λ ė − k sat(s/φ)`` with ``k = F + η`` (``η = 1/2``) and a boundary layer
``φ = 1/10`` against chattering. The checker proves, for **every** load within the bound:

* the sliding variable is within ``φ`` from ``(s0 − φ)/η = 1.8`` s on;
* the error never exceeds ``max(e0, max(s0, φ)/λ) = 0.05``, and then tends to within
  ``φ/λ = 0.005``.

A simulation with one particular load (a sine and a step) shows the bounds hold for it.

Refused: a gain below ``F + η`` (the margin is named), a reaching time shorter than the
guarantee, and a peak error below the guaranteed bound.

The numbers are invented for the example.

Usage:
    python3 sliding_mode.py            # build, check, print a summary
    python3 sliding_mode.py --write    # also refresh examples/certificates/

Question: Does a positioning stage hold its target despite an unknown load?
Topic: Control
"""

from __future__ import annotations

import json
import math
import sys
from copy import deepcopy
from fractions import Fraction

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, sliding_mode_certificate

LOAD_BOUND = 2                     # F: largest load, in units of acceleration
MARGIN = Fraction(1, 2)            # eta
LAYER = Fraction(1, 10)            # phi
SLOPE = 20                         # lambda, 1/s
E0 = Fraction(1, 20)               # initial error, rad
S0 = SLOPE * E0                    # initial sliding variable (the stage starts at rest)
SIM_STEP = 1e-4                    # simulation step, s
SIM_TIME = 4.0                     # simulated time, s


def simulate(k: float):
    """Largest |e| and largest |s| after the reaching time, for one load within the bound."""
    e, de = float(E0), 0.0
    peak, late = 0.0, 0.0
    reach = float((S0 - LAYER) / MARGIN)
    for i in range(int(SIM_TIME / SIM_STEP)):
        t = i * SIM_STEP
        load = 1.5 * math.sin(5 * t) + (0.5 if t > 2 else -0.5)
        s = de + SLOPE * e
        u = -SLOPE * de - k * max(-1.0, min(1.0, s / float(LAYER)))
        e, de = e + SIM_STEP * de, de + SIM_STEP * (load + u)
        peak = max(peak, abs(e))
        if t >= reach:
            late = max(late, abs(s))
    return peak, late


def main() -> int:
    good = sliding_mode_certificate(LOAD_BOUND, MARGIN, LAYER, SLOPE, S0, E0)
    weak = sliding_mode_certificate(LOAD_BOUND, MARGIN, LAYER, SLOPE, S0, E0,
                                    k=Fraction(22, 10))
    hasty = deepcopy(good)
    hasty["reach"] = {"num": 1, "den": 1}
    tight = deepcopy(good)
    tight["peak"] = {"num": 1, "den": 25}
    bad = {"sliding_gain_too_small": weak, "sliding_reach_too_short": hasty,
           "sliding_peak_too_small": tight}
    peak, late = simulate(float(LOAD_BOUND + MARGIN))
    print(f"proved for every load |d| ≤ {LOAD_BOUND}: |s| ≤ {float(LAYER)} after "
          f"{float((S0 - LAYER) / MARGIN)} s, |e| ≤ {float(max(E0, S0 / SLOPE))} rad")
    print(f"simulation with one load: largest |e| = {peak:.4f} rad, "
          f"largest |s| after reaching = {late:.4f}")
    results = check([good] + list(bad.values()))
    names = ["sliding_stage"] + [f"(should fail) {k}" for k in bad]
    ok_all = peak <= float(max(E0, S0 / SLOPE)) and late <= float(LAYER)
    print()
    for name, res in zip(names, results):
        print(f"{name:40s} {res.verdict if res.ok else 'REFUSED: ' + str(res.error)}")
        ok_all &= res.ok != name.startswith("(should fail)")
    if "--write" in sys.argv:
        out = ENGLIB_HOME / "examples" / "certificates"
        for name, c in [("valid_sliding_stage", good)] + \
                [(f"invalid_{k}", c) for k, c in bad.items()]:
            (out / f"{name}.json").write_text(json.dumps(c, indent=1) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
