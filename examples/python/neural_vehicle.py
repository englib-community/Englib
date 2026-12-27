#!/usr/bin/env python3
"""A vehicle kept in its lane by a neural network, with products of its states, proved at every
instant. All data are invented.

A vehicle at about 10 m/s follows a straight lane. Its state is the distance ``y`` from the middle
of the lane (m), its direction ``a`` (rad) and its speed above 10 m/s, ``s``. It moves by the usual
kinematic model, with two products: ``y' = (10 + s) sin(a)`` and ``a' = (10 + s) k``. A network of
ten tanh neurons gives the curvature ``k`` of the path (at most 0.2 per metre) and the acceleration
``s'`` (at most 2 m/s²), from a reading of the state every 50 ms, held until the next one. It was
trained to imitate a limited linear law. Side wind, slopes and sensor errors are bounded. The model
leaves out the slip of the tyres.

- ``neural-loop`` with a ``period``: from any state of a first region (up to 1.5 m from the middle,
  0.4 rad, 1 m/s too fast or too slow), the state goes through six regions, then stays in the last
  one for ever. At every instant ``|y|`` is at most 1.65 m and the speed is between 9 and 11 m/s.
- ``neural-loop`` with the model of a solver that goes step by step (``x + 0.05 x'``, an Euler
  step): the claim holds for this formula at each step. It says less: the error of the formula must
  be in the disturbance, and nothing is said between two steps.
- For a wind that pushes the vehicle by 1 m/s, the claim is false: a simulation finds a state that
  leaves.
- refused: the first proofs with this wind, and a limit of 1.4 m instead of 1.65.

Usage:
    python3 neural_vehicle.py            # build, check, print a summary
    python3 neural_vehicle.py --write    # also refresh examples/certificates/

Question: Does a neural network keep a vehicle in its lane at every instant, when its motion depends
on products of its states?
Topic: Control
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, GraphCounterexample, check, neural_loop_certificate,
                         neural_loop_regions)

#: The speed that the vehicle should keep (m/s) and the time between two readings (s).
SPEED, PERIOD = 10, F(1, 20)
#: The largest curvature (1/m) and the largest acceleration (m/s²).
COMMANDS = [F(1, 5), 2]
#: The speed of the state: node 0 is ``(y, a, s, k, s')``, node 7 is ``(10 + s) (sin a, k)``, and
#: the last node ``(y', a', s')``.
PLANT = [
    {"op": "sparse", "rows": [[[1, 1]]], "bias": [0]}, {"op": "sin"},
    {"op": "dense", "weights": [[1], [0]], "bias": [0, 0]},
    {"op": "sparse", "input": 0, "rows": [[], [[3, 1]]], "bias": [0, 0]},
    {"op": "add", "inputs": [3, 4]},
    {"op": "sparse", "input": 0, "rows": [[[2, 1]], [[2, 1]]], "bias": [SPEED, SPEED]},
    {"op": "mul", "inputs": [5, 6]},
    {"op": "sparse", "rows": [[[0, 1]], [[1, 1]], []], "bias": [0, 0, 0]},
    {"op": "sparse", "input": 0, "rows": [[], [], [[4, 1]]], "bias": [0, 0, 0]},
    {"op": "add", "inputs": [8, 9]}]
#: An Euler step of the same model: ``x + PERIOD x'``.
STEP = PLANT + [
    {"op": "dense", "weights": [[PERIOD * (i == j) for j in range(3)] for i in range(3)],
     "bias": [0, 0, 0]},
    {"op": "sparse", "input": 0, "rows": [[[0, 1]], [[1, 1]], [[2, 1]]], "bias": [0, 0, 0]},
    {"op": "add", "inputs": [11, 12]}]
#: The weights of the two layers, in multiples of 1 / 4096 (no bias).
WEIGHTS = [
    [[63, 40, 700], [-318, -2330, -131], [196, 858, -540], [-398, -3017, 18], [-76, -115, -625],
     [-448, -3102, -65], [270, 2778, -155], [25, -1625, -306], [-16, -62, -727], [-457, -2983, 7]],
    [[-491, 2203, -2056, 3378, 402, 3244, -2778, 1329, 187, 4664],
     [-4058, 888, 2890, 696, 1626, -421, 2118, 1579, 5414, 755]]]


def controller() -> list[dict]:
    """The network, from the state to the two commands."""
    nodes = []
    for w in WEIGHTS:
        nodes += [{"op": "dense", "weights": [[F(a, 4096) for a in row] for row in w],
                   "bias": [0] * len(w)}, {"op": "tanh"}]
    return nodes + [{"op": "dense", "weights": [[COMMANDS[0], 0], [0, COMMANDS[1]]],
                     "bias": [0, 0]}]


#: Per second: a side wind (m/s), an error of the direction (rad/s) and a slope (m/s²).
DISTURBANCE = [F(1, 20), F(1, 100), F(1, 10)]
LOOP = dict(nodes=controller(), command_error=[F(1, 500), F(1, 20)],
            measurement_error=[F(1, 50), F(1, 500), F(1, 20)],
            # the directions in which the distance and the direction shrink together, and the speed
            basis=[[1, 1, 0], [F(-1, 5), F(-2, 5), 0], [0, 0, 1]])
INSTANT = dict(LOOP, plant=PLANT, period=PERIOD, disturbance=DISTURBANCE)
STEPS = dict(LOOP, plant=STEP, disturbance=[PERIOD * a for a in DISTURBANCE])
START = ([-1, F(-1, 2), -1], [1, F(1, 2), 1])
#: The regions of the chain: more of them would follow the state closer to the middle.
REGIONS = 6


def limits(y):
    """``|y|`` at most ``y`` and the speed within 1 m/s of what it should be."""
    return [([1, 0, 0], y), ([-1, 0, 0], y), ([0, 0, 1], 1), ([0, 0, -1], 1)]


def proof(loop, name):
    regions = neural_loop_regions(start=START, max_regions=REGIONS, **loop)
    return neural_loop_certificate(regions=regions, limits=limits(F("1.65")), **loop, name=name)


GOOD = {"neural_loop_vehicle": proof(INSTANT, "Vehicle in its lane, at every instant"),
        "neural_loop_vehicle_steps": proof(STEPS, "Vehicle in its lane, Euler steps of 50 ms")}
_proof = GOOD["neural_loop_vehicle"]
WIND = [1] + DISTURBANCE[1:]
BAD = {"neural_loop_vehicle_wind": dict(_proof, disturbance=[str(a) for a in WIND],
                                        name="The same proofs, a side wind of 1 m/s"),
       "neural_loop_vehicle_limit": dict(_proof, name="The same proofs, a narrower lane", limits=[
           {**_proof["limits"][0], "bound": "7/5"}] + _proof["limits"][1:])}


def leaving():
    """A state that leaves the first region with the stronger wind."""
    try:
        neural_loop_certificate(regions=[START], **dict(INSTANT, disturbance=WIND))
    except GraphCounterexample as e:
        return e.input
    return None


def main() -> int:
    for name, c in GOOD.items():
        last = [float(F(a)) for a in c["regions"][-1]["high"]]
        print(f"{name}: {len(c['regions'])} regions, then |y| <= {last[0] + last[1]:.2f} m and the "
              f"speed within {last[2]:.2f} m/s at the readings")
    x = leaving()
    ok_all = x is not None
    if x is not None:
        print(f"a wind of 1 m/s: the state {[round(float(a), 3) for a in x]} leaves")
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
