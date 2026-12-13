#!/usr/bin/env python3
"""Certify a control loop for every response time of its task, up to a bound.

A timing analysis of the controller's code gives a bound ``R`` on its response time: from the
instant it samples the state to the moment its command is ready. The actuator applies the
latest command ready at each sampling instant. So the delay of the loop is ``1`` to
``D = ⌈R / h⌉`` samples, and may change at every step (commands may even overtake each other).
The certificate (``response-time-jitter``) proves that the loop is stable for **every**
sequence of response times within ``R``: one Lyapunov matrix for every delay from 1 to ``D``,
whose loops the checker builds itself from ``A``, ``B``, ``K`` and ``D``.

Plant: a double integrator (position, speed) sampled every ``PERIOD`` seconds, with the
feedback ``u = K x``.

Cases:
* ``motor``: response times up to ``RESPONSE`` (2 samples of delay at most): certified;
* ``motor_slower_task`` (tampered): the same certificate, claimed for response times up to
  ``SLOWER``: refused, those need another delay and a certificate for it;
* ``motor_other_gain`` (tampered): the certificate reused for another gain: refused.

Usage:
    python3 response_time.py            # build, check, print a summary
    python3 response_time.py --write    # also refresh examples/certificates/

Question: Is a control loop stable for every response time of its task up to a bound?
Topic: Control
"""

from __future__ import annotations

import copy
import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, response_time_certificate

PERIOD = F(1, 10)                         # s
A = [[1, PERIOD], [0, 1]]
B = [[PERIOD * PERIOD / 2], [PERIOD]]
K = [[-F(1, 2), -F(6, 5)]]                # u = K x
RESPONSE = F(15, 100)                     # s, from a worst-case timing analysis
SLOWER = F(25, 100)                       # s


def rat(x: F) -> dict:
    """A fraction as the certificate writes it."""
    return {"num": x.numerator, "den": x.denominator}


def main() -> int:
    good = {"motor": response_time_certificate(A, B, K, period=PERIOD,
                                               max_response_time=RESPONSE)}
    bad = {}
    c = copy.deepcopy(good["motor"])
    c["maxResponseTime"] = rat(SLOWER)
    bad["slower_task"] = c
    c = copy.deepcopy(good["motor"])
    c["K"] = [[rat(F(-2)), rat(F(-6, 5))]]
    bad["other_gain"] = c
    results = check(list(good.values()) + list(bad.values()))
    names = list(good) + [f"(refused) motor_{k}" for k in bad]
    ok_all = True
    for name, res in zip(names, results):
        expected = not name.startswith("(refused)")
        print(f"{name:32s} {res.verdict if res.ok else 'REJECTED: ' + str(res.error)}")
        ok_all &= res.ok == expected
    if "--write" in sys.argv:
        out = ENGLIB_HOME / "examples" / "certificates"
        for name, c in good.items():
            (out / f"valid_response_time_{name}.json").write_text(json.dumps(c) + "\n")
        for name, c in bad.items():
            (out / f"invalid_response_time_motor_{name}.json").write_text(json.dumps(c) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
