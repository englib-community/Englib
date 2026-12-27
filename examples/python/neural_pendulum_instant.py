#!/usr/bin/env python3
"""An inverted pendulum with its true sine, held up by a neural network, proved at every instant.
All data are invented.

A rod of 0.5 m stands on a motor and falls over without control. Its angle follows a differential
equation, ``angle'' = 19.62 sin(angle) + u + w(t)``, where the disturbance ``w(t)`` may change at
every instant. Every 40 ms, a small network (eight tanh neurons, then a last tanh that limits the
command) reads the angle and the speed, and its command is held until the next reading. The motor
gives at most 15 rad/s², less than gravity does when the rod lies flat (19.62), so no controller can
hold it from everywhere. The network was trained to imitate a limited linear law.

``neural_pendulum.py`` proves such a loop for a linear model and at each step only. Here the sine is
the true one and nothing is left between the readings:

- ``neural-loop``: from any state of a first region (up to 1.2 rad, 69 degrees from the vertical),
  the state goes through about 35 regions, each inside the one before, then stays in the last one
  (less than 0.07 rad) for ever. The angle never goes beyond 1.24 rad, between two readings too.
- For a region 1.4 times as large it is false: a simulation finds a state that leaves.
- refused: the same proofs with a motor error of 2 rad/s² instead of 0.1; with a reading every 50
  ms; and with a box of the change during a period that is too small.

Usage:
    python3 neural_pendulum_instant.py            # build, check, print a summary
    python3 neural_pendulum_instant.py --write    # also refresh examples/certificates/

Question: Does a neural network keep a nonlinear machine in its safe region at every instant, not
only when it reads its sensors?
Topic: Control
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, GraphCounterexample, check, neural_loop_certificate,
                         neural_loop_regions)

#: Gravity over the length (1/s²), the largest command (rad/s²) and the time between readings (s).
GRAVITY, COMMAND, PERIOD = F(1962, 100), 15, F(1, 25)
#: The speed of the state: node 0 is ``(angle, speed, u)``, the last node ``(angle', speed')``.
PLANT = [
    {"op": "sparse", "rows": [[[0, 1]]], "bias": [0]}, {"op": "sin"},
    {"op": "dense", "weights": [[0], [GRAVITY]], "bias": [0, 0]},
    {"op": "sparse", "input": 0, "rows": [[[1, 1]], [[2, 1]]], "bias": [0, 0]},
    {"op": "add", "inputs": [3, 4]}]
#: The weights of the two layers, in multiples of 1 / 4096 (no bias).
WEIGHTS = [
    [[2188, 566], [2841, 660], [-2571, -475], [2015, 233], [-2890, -926], [-2666, -520],
     [-3521, 26], [-3703, -918]],
    [[-4925, -3069, 3986, -134, 2189, 4479, 150, 2732]]]


def controller() -> list[dict]:
    """The network, from the state to the command."""
    nodes = []
    for w in WEIGHTS:
        nodes += [{"op": "dense", "weights": [[F(a, 4096) for a in row] for row in w],
                   "bias": [0] * len(w)}, {"op": "tanh"}]
    return nodes + [{"op": "dense", "weights": [[COMMAND]], "bias": [0]}]


LOOP = dict(plant=PLANT, period=PERIOD, nodes=controller(), disturbance=[0, F(1, 10)],
            command_error=[F(1, 10)], measurement_error=[F(1, 1000), F(1, 100)],
            # the directions in which the controlled pendulum shrinks at its own pace
            basis=[[1, 1], [-4, -8]])
#: The first region: its size along the two directions (rad).
SIZE = [F(4, 5), F(2, 5)]
LIMITS = [([1, 0], F("1.24")), ([-1, 0], F("1.24"))]


def box(size):
    """The region of this size."""
    return [-a for a in size], list(size)


REGIONS = neural_loop_regions(start=box(SIZE), **LOOP)
PROOF = neural_loop_certificate(regions=REGIONS, limits=LIMITS, **LOOP,
                                name="Pendulum with its sine, a reading every 40 ms")
_first = PROOF["regions"][0]
GOOD = {"neural_loop_pendulum_instant": PROOF}
BAD = {
    "neural_loop_pendulum_instant_motor": dict(
        PROOF, commandError=[2], name="The same proofs, a motor error of 2 rad/s²"),
    "neural_loop_pendulum_instant_slow": dict(
        PROOF, period="1/20", name="The same proofs, a reading every 50 ms"),
    "neural_loop_pendulum_instant_drift": dict(
        PROOF, regions=[{**_first, "drift": {"low": ["-1/100"] * 2, "high": ["1/100"] * 2}}]
        + PROOF["regions"][1:], name="The state moves more than this during a period")}


def leaving():
    """A state that leaves a region 1.4 times as large as the first one."""
    try:
        neural_loop_certificate(regions=[box([a * F(7, 5) for a in SIZE])], **LOOP)
    except GraphCounterexample as e:
        return e.input
    return None


def main() -> int:
    angle = [float(sum(region[1])) for region in REGIONS]
    print(f"{len(REGIONS)} regions: the angle is at most {angle[0]:.3f} rad at the first reading, "
          f"then {angle[-1]:.3f} rad for ever")
    x = leaving()
    ok_all = x is not None
    if x is not None:
        print(f"a region 1.4 times as large: the state {[round(float(a), 3) for a in x]} leaves")
    results = check(list(GOOD.values()) + list(BAD.values()))
    names = list(GOOD) + [f"(should fail) {k}" for k in BAD]
    for name, res in zip(names, results):
        print(f"{name:52s} {res.verdict if res.ok else 'REFUSED: ' + str(res.error)[:120]}")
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
