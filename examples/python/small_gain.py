#!/usr/bin/env python3
"""Can the motor's unmodelled actuator dynamics destabilise the servo?

The servo of ``lqr_servo.py`` was designed for a model in which the command reaches the motor
exactly. The real amplifier adds its own dynamics; what the model misses is an error ``Δ``
added to the command. Seen from that error, the closed loop amplifies energy by at most
``γ₁ ≈ 1.11``. The small-gain theorem: any error dynamics of gain ``γ₂`` with ``γ₁γ₂ < 1``
(here below about 0.9) leaves the loop stable, however the error behaves inside that bound.

Two amplifier errors are checked, each modelled as a first-order lag with pole 0.5: gain 0.2
and gain 0.8, both accepted. Refused: an error of gain 1 (the loop gain is then above one), a
gain claimed for the error below its true one, and an error with the wrong number of
inputs.

The numbers are invented for the example.

Usage:
    python3 small_gain.py            # build, check, print a summary
    python3 small_gain.py --write    # also refresh examples/certificates/

Question: Can unmodelled actuator dynamics destabilise a servo (small gain)?
Topic: Control
"""

from __future__ import annotations

import json
import sys
from copy import deepcopy
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, bounded_real_certificate, check, small_gain_certificate

A = [[1, F("0.01")], [0, F("0.98")]]
B = [[0], [F("0.1")]]
GAIN = [[F("-26.07"), F("-3.402")]]
ACL = [[A[i][j] + B[i][0] * GAIN[0][j] for j in range(2)] for i in range(2)]
LOOP = (ACL, B, GAIN, [[0]])          # from the command error Δ to the command F x


def lag(gain) -> tuple:
    """A first-order lag ``s⁺ = s/2 + w``, ``z = gain·s/2``: its peak gain is ``gain``."""
    g = F(gain)
    return ([[F(1, 2)]], [[1]], [[g / 2]], [[0]])


def main() -> int:
    small = small_gain_certificate(LOOP, lag("0.2"))
    large = small_gain_certificate(LOOP, lag("0.8"))
    too_large = deepcopy(small)
    too_large["second"] = bounded_real_certificate(*lag(1))
    low_claim = deepcopy(large)
    low_claim["second"]["gamma2"] = {"num": 1, "den": 4}
    two_inputs = deepcopy(small)
    two_inputs["second"] = bounded_real_certificate([[F(1, 2)]], [[1, 1]], [[F(1, 10)]],
                                                    [[0, 0]])
    bad = {"small_gain_unit_error": too_large, "small_gain_low_claim": low_claim,
           "small_gain_shapes": two_inputs}
    results = check([small, large] + list(bad.values()))
    g = lambda c: (c["gamma2"]["num"] / c["gamma2"]["den"]) ** 0.5
    for name, c in (("lag of gain 0.2", small), ("lag of gain 0.8", large)):
        print(f"{name:16s} γ₁ ≤ {g(c['first']):.4f}, γ₂ ≤ {g(c['second']):.4f}, "
              f"γ₁γ₂ ≤ {g(c['first']) * g(c['second']):.4f}")
    names = ["small_gain_lag_02", "small_gain_lag_08"] + \
        [f"(should fail) {k}" for k in bad]
    ok_all = True
    print()
    for name, res in zip(names, results):
        print(f"{name:34s} {res.verdict if res.ok else 'REFUSED: ' + str(res.error)}")
        ok_all &= res.ok != name.startswith("(should fail)")
    if "--write" in sys.argv:
        out = ENGLIB_HOME / "examples" / "certificates"
        for name, c in [("valid_small_gain_lag_02", small),
                        ("valid_small_gain_lag_08", large)] + \
                [(f"invalid_{k}", c) for k, c in bad.items()]:
            (out / f"{name}.json").write_text(json.dumps(c, indent=1) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
