#!/usr/bin/env python3
"""An inverted pendulum held up by a neural network, proved at every step. All data are invented.

A rod of 0.5 m stands on a motor and falls over without control. Every 20 ms, a small network (two
layers of six tanh neurons, then a last tanh that limits the command) reads the angle and the speed,
and gives the acceleration that the motor adds, at most 12 rad/s². Near the upright position the
pendulum follows a linear model. The readings are wrong by up to 0.0005 rad and 0.005 rad/s, the
command by 0.05 rad/s² (rounding of the network and motor), and a disturbance pushes at each step.

- ``neural-loop``: from any state of a first region (up to 0.13 rad, 7.4 degrees), the state goes
  through 23 regions, each inside the one before, then stays in the last one (0.048 rad) for ever,
  whatever the errors at each step within their bounds. So the angle never goes beyond 0.131 rad.
- With readings of the speed 40 times worse, it is false: the producer returns a state that leaves.
- refused: the same proofs, with a motor error of 3 rad/s² instead of 0.05.

Usage:
    python3 neural_pendulum.py            # build, check, print a summary
    python3 neural_pendulum.py --write    # also refresh examples/certificates/

Question: Does a neural network keep an unstable machine in its safe region for ever?
Topic: Control
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, GraphCounterexample, check, neural_loop_certificate,
                         neural_loop_regions)

#: The plant over a step of 20 ms: angle (rad) and speed (rad/s), g / l = 9.81 / 0.5 per s².
A = [[F("1.003924"), F("0.02")], [F("0.3924"), F("1.003924")]]
B = [[F("0.0002")], [F("0.02")]]
#: The weights of the three layers, in multiples of 1 / 4096 (no bias).
WEIGHTS = [
    [[1426, 1012],
     [-2713, -678],
     [-3066, 3550],
     [4746, -2209],
     [3290, 102],
     [3852, -974]],
    [[-3310, -687, -620, -436, -2922, -467],
     [-2093, 2217, 536, 1073, -1482, 304],
     [-1439, -3335, 753, 521, 3339, 598],
     [103, -2657, -721, -1666, 3957, 393],
     [-2107, 1281, 1528, 3685, -3240, -2367],
     [3668, -3827, -1034, 1434, -1290, -1507]],
    [[4100, 5934, -5769, -5029, 3010, -2957]]]
#: The largest command, in rad/s².
COMMAND = 12


def controller() -> list[dict]:
    """The network, from the state to the command."""
    nodes = []
    for w in WEIGHTS:
        nodes += [{"op": "dense", "weights": [[F(a, 4096) for a in row] for row in w],
                   "bias": [0] * len(w)}, {"op": "tanh"}]
    return nodes + [{"op": "dense", "weights": [[COMMAND]], "bias": [0]}]


LOOP = dict(A=A, B=B, nodes=controller(), disturbance=[F(1, 20000), F(1, 200)],
            command_error=[F(1, 20)], measurement_error=[F(1, 2000), F(1, 200)],
            # the directions in which the controlled pendulum shrinks at its own pace
            basis=[[F("0.19"), F("-0.09")], [-1, 1]])
START = ([F(-2, 5), F(-3, 5)], [F(2, 5), F(3, 5)])
LIMITS = [([1, 0], F("0.131")), ([-1, 0], F("0.131"))]

REGIONS = neural_loop_regions(start=START, **LOOP)
PROOF = neural_loop_certificate(regions=REGIONS, limits=LIMITS, **LOOP,
                                name="Pendulum on a motor, tanh network, 20 ms")
GOOD = {"neural_loop_pendulum": PROOF}
BAD = {"neural_loop_pendulum_motor": dict(PROOF, commandError=[3],
                                          name="The same proofs, a motor error of 3 rad/s²")}


def angle(region) -> float:
    """The greatest angle of a region, in rad."""
    return float(sum(abs(a) * b for a, b in zip(LOOP["basis"][0], region[1])))


def leaving():
    """A state that leaves the first region when the speed is read 40 times worse."""
    try:
        neural_loop_certificate(regions=REGIONS[:1], **{**LOOP, "measurement_error":
                                                        [F(1, 2000), F(1, 5)]})
    except GraphCounterexample as e:
        return e.input
    return None


def main() -> int:
    print(f"{len(REGIONS)} regions: the angle is at most {angle(REGIONS[0]):.3f} rad at first, "
          f"then {angle(REGIONS[-1]):.3f} rad")
    x = leaving()
    ok_all = x is not None
    if x is not None:
        print(f"speed read 40 times worse: the state {[round(float(a), 3) for a in x]} may leave")
    results = check(list(GOOD.values()) + list(BAD.values()))
    names = list(GOOD) + [f"(should fail) {k}" for k in BAD]
    for name, res in zip(names, results):
        print(f"{name:42s} {res.verdict if res.ok else 'REFUSED: ' + str(res.error)[:120]}")
        ok_all &= res.ok != name.startswith("(should fail)")
    if "--write" in sys.argv:
        out = ENGLIB_HOME / "examples" / "certificates"
        for prefix, certs in (("valid", GOOD), ("invalid", BAD)):
            for name, c in certs.items():
                (out / f"{prefix}_{name}.json").write_text(json.dumps(c) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
