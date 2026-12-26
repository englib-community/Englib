#!/usr/bin/env python3
"""A nonlinear plant and its neural controller, as one graph: an inverted pendulum with its sine.

``neural_pendulum.py`` keeps an inverted pendulum upright with a neural network, for the linear
model that holds near the top, where the sine of the angle is about the angle. Here the model keeps
the sine, so the region may be wide: up to 0.8 radians (46 degrees) from the vertical.

One time step of 0.05 s (an explicit step of the model, not the motion of a real pendulum) is::

    angle' = angle + 0.05 speed
    speed' = speed + 0.05 (19.62 sin(angle) - 30 tanh(2 angle + 7/15 speed))

The state is written in two coordinates ``z``, whose axes are the two directions in which the
controlled pendulum slows down. The certificate claims that every state with both coordinates in
[-1, 1] goes, after one step, to a state with both coordinates in [-1, 1]. So the state stays there
at every step.

- ``net-graph-proof`` proves it: the sine and the tanh are each replaced by lines, and the checker
  finds the lines itself.
- ``net-graph-deployed`` proves it for the step as computed in ``binary32``, the region still being
  that of the numbers the program reads.
- For a region 1.25 times as large the claim is false, and the producer returns a state that leaves
it.
- refused: the first proof, claimed for the larger region; and a bound of 0.9 instead of 1.

Usage:
    python3 pendulum_sine.py            # build, check, print a summary
    python3 pendulum_sine.py --write    # also refresh examples/certificates/

Question: Does a neural controller keep a pendulum upright far from the vertical, where its model is
not linear?
Topic: Control
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, GraphCounterexample, check, net_graph_deployed_certificate,
                         net_graph_proof_certificate)

#: The time step (s), gravity over the length (1/s²), and the largest acceleration of the motor.
STEP, GRAVITY, MOTOR = F(1, 20), F(1962, 100), 30
#: The gains of the controller for the angle and the speed, inside the tanh.
GAINS = [F(60, MOTOR), F(14, MOTOR)]
#: The two directions of the coordinates: speed over angle (1/s).
SLOW, FAST = -4, -10
#: The regions: the angle that each coordinate may give (rad), proved and too large.
REGION, TOO_LARGE = F(2, 5), F(1, 2)


def step(size):
    """One step of the controlled pendulum, in the coordinates of a region of this size."""
    gap = size * (FAST - SLOW)
    return [
        {"op": "dense", "weights": [[size, size], [size * SLOW, size * FAST]], "bias": [0, 0]},
        {"op": "dense", "weights": [GAINS], "bias": [0]}, {"op": "tanh"},
        {"op": "sparse", "input": 1, "rows": [[[0, 1]]], "bias": [0]}, {"op": "sin"},
        {"op": "dense", "input": 1, "weights": [[1, STEP], [0, 1]], "bias": [0, 0]},
        {"op": "dense", "input": 5, "weights": [[0], [STEP * GRAVITY]], "bias": [0, 0]},
        {"op": "dense", "input": 3, "weights": [[0], [-STEP * MOTOR]], "bias": [0, 0]},
        {"op": "add", "inputs": [6, 7]}, {"op": "add", "inputs": [9, 8]},
        {"op": "dense", "weights": [[FAST / gap, -1 / gap], [-SLOW / gap, 1 / gap]],
         "bias": [0, 0]}]


def stays(bound=1):
    """The claims: each coordinate after the step is between ``-bound`` and ``bound``."""
    return [([1, 0], bound), ([-1, 0], bound), ([0, 1], bound), ([0, -1], bound)]


SQUARE = dict(input_low=[-1, -1], input_high=[1, 1])
GOOD = {
    "net_graph_proof_pendulum_sine": net_graph_proof_certificate(
        nodes=step(REGION), **SQUARE, claims=stays(), name="pendulum with its sine, one step"),
    "net_graph_deployed_pendulum_sine": net_graph_deployed_certificate(
        nodes=step(REGION), **SQUARE, claims=stays(), fmt="binary32",
        library={"sin": 4, "tanh": 4}, name="pendulum with its sine, one step in binary32")}
_proof = GOOD["net_graph_proof_pendulum_sine"]
BAD = {
    "net_graph_proof_pendulum_sine_large": {**_proof, "nodes": json.loads(json.dumps(
        step(TOO_LARGE), default=str))},
    "net_graph_proof_pendulum_sine_tight": {
        **_proof, "claims": [{**c, "bound": "9/10"} for c in _proof["claims"]]}}


def main() -> int:
    ok_all = True
    try:
        net_graph_proof_certificate(nodes=step(TOO_LARGE), **SQUARE, claims=stays())
        ok_all = False
    except GraphCounterexample as e:
        print(f"region {float(2 * TOO_LARGE)} rad: the state z = "
              f"{[round(float(v), 3) for v in e.input]} leaves it")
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
