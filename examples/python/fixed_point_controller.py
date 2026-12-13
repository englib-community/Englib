#!/usr/bin/env python3
"""Certify a position controller computed with integers: no overflow, states within bounds.

A motor moves a load: position ``x`` (rad) and speed ``v`` (rad/s), sampled every ``PERIOD``
seconds, ``x[k+1] = A x[k] + B u[k]`` with ``u`` the commanded acceleration. The controller runs
on a microcontroller without floating point:

* the position is read as an integer with step ``POSITION_STEP`` and the speed with step
  ``SPEED_STEP``, both rounded to nearest (error half a step);
* the gains are integers, ``GAIN``, multiplied with the readings in an integer accumulator;
* the command is the accumulator times ``SCALE``, rounded to nearest (error ``SCALE / 2``).

So the real controller is not ``u = K x``: its gain is ``K_q = SCALE · GAIN / step`` and every
command is off by a bounded amount. The certificate (``fixed-point-controller``) proves that
from every start in an ellipsoid, at every step, whatever the rounding: ``|x| ≤ X_MAX``,
``|v| ≤ V_MAX``, every reading fits in ``READING_BITS`` bits and every accumulator in
``ACCUMULATOR_BITS`` bits (signed). The producer finds the ellipsoid; Lean checks it.

Cases:
* ``motor``: certified with a 32-bit accumulator;
* ``motor_16_bit_accumulator``: the same with a 16-bit accumulator: refused, the accumulator
  would overflow (the message names its largest term);
* ``motor_coarse_rounding`` (tampered): the same ellipsoid with readings 64 times coarser:
  refused, the rounding could push the state out;
* ``motor_other_gain`` (tampered): another gain than the ellipsoid was made for: refused.

Usage:
    python3 fixed_point_controller.py            # build, check, print a summary
    python3 fixed_point_controller.py --write    # also refresh examples/certificates/

Question: Does a controller computed with integers keep its states within bounds and never
    overflow?
Topic: Control
"""

from __future__ import annotations

import copy
import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check
from englib_cert import fixed_point_controller_certificate as certificate

PERIOD = F(1, 100)                        # s
A = [[1, PERIOD], [0, 1]]                 # position, speed
B = [[PERIOD * PERIOD / 2], [PERIOD]]     # commanded acceleration
POSITION_STEP, SPEED_STEP = F(1, 1024), F(1, 256)   # rad, rad/s per count
SCALE = F(1, 4096)                        # rad/s² per accumulator count
GAIN = [[-400, -320]]                     # K_q = SCALE · GAIN / step = [-100, -20]
X_MAX, V_MAX = 2, 10                      # rad, rad/s
READING_BITS, ACCUMULATOR_BITS = 16, 32
COARSE = 64                               # tampering: readings this many times coarser


def rat(x: F) -> dict:
    """A fraction as the certificate writes it."""
    return {"num": x.numerator, "den": x.denominator}


def build(accumulator_bits: int) -> dict:
    """The certificate of the motor controller with an accumulator of the given width."""
    return certificate(A, B, GAIN, scale=SCALE, step=[POSITION_STEP, SPEED_STEP],
                       measurement_error=[POSITION_STEP / 2, SPEED_STEP / 2],
                       command_error=SCALE / 2, state_bound=[X_MAX, V_MAX],
                       measurement_bits=READING_BITS, accumulator_bits=accumulator_bits)


def main() -> int:
    good = {"motor": build(ACCUMULATOR_BITS)}
    bad = {"16_bit_accumulator": build(16)}
    c = copy.deepcopy(good["motor"])
    c["step"] = [rat(POSITION_STEP * COARSE), rat(SPEED_STEP * COARSE)]
    c["measurementError"] = [rat(POSITION_STEP * COARSE / 2), rat(SPEED_STEP * COARSE / 2)]
    c["gain"] = [[g * COARSE for g in GAIN[0]]]
    bad["coarse_rounding"] = c  # same loop, much larger rounding of the readings
    c = copy.deepcopy(good["motor"])
    c["gain"] = [[-480, -320]]
    bad["other_gain"] = c  # the ellipsoid was made for another gain
    results = check(list(good.values()) + list(bad.values()))
    names = list(good) + [f"(refused) motor_{k}" for k in bad]
    ok_all = True
    for name, res in zip(names, results):
        expected = not name.startswith("(refused)")
        print(f"{name:36s} {res.verdict if res.ok else 'REJECTED: ' + str(res.error)}")
        ok_all &= res.ok == expected
    if "--write" in sys.argv:
        out = ENGLIB_HOME / "examples" / "certificates"
        for name, c in good.items():
            (out / f"valid_fixed_point_{name}.json").write_text(json.dumps(c) + "\n")
        for name, c in bad.items():
            (out / f"invalid_fixed_point_motor_{name}.json").write_text(json.dumps(c) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
