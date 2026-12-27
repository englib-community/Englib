#!/usr/bin/env python3
"""Claims beside the code: a beam and a small network with proved limits, guarded at each call.

`@englib.proved` states a claim about a function, for every input in some ranges. The first call
proves it and stores the proof in a file. Each later call only checks that its inputs are in these
ranges. The examples of the page docs/daily-usage.md, with their real output. All data are invented.

Usage:
    python3 claims_beside_code.py

Question: Can my program refuse an input for which nothing was proved?
Topic: Start here
"""

import os
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "python"))

import englib  # noqa: E402

# A program leaves this out: its proofs are stored in the folder englib_proofs beside it.
folder = tempfile.TemporaryDirectory()
os.environ["ENGLIB_PROOFS"] = folder.name


def attempt(what, call):
    """Print what a call gives, or the exception."""
    try:
        print(f"{what}: {call()}")
    except englib.EnglibError as e:
        print(f"{what}: {type(e).__name__}: {e}")


# 1. A design formula
# -------------------------------------------------------------------------------

@englib.proved(w=(20e3, 25e3), L=(5.8, 6.2), ensures=lambda s: s <= 235e6)
def stress(w, L):
    """Bending stress (Pa) of a beam: w L² / 8 / W, with W = 557 cm³."""
    return w * L**2 / 8 / 557e-6


attempt("a beam of 6.0 m", lambda: stress(22e3, 6.0))
attempt("a beam of 6.5 m", lambda: stress(22e3, 6.5))


@englib.proved(w=(20e3, 25e3), L=(5.8, 6.6), ensures=lambda s: s <= 235e6)
def longer(w, L):
    return w * L**2 / 8 / 557e-6


attempt("beams up to 6.6 m", longer.prove)

# The same question once, without a decorator; a comparison needs one answer for all inputs.
attempt("is the stress positive?", lambda: englib.prove(
    stress, lambda s: s >= 0, w=(20e3, 25e3), L=(5.8, 6.2)).summary)
try:
    englib.prove(lambda L: 1 / L if L > 6 else 0, lambda y: y <= 1, L=(5.8, 6.2))
except TypeError as e:
    print(f"a formula with `if`: {e}")

# 2. A network
# --------------------------------------------------------------------------------------

# (weights, biases) of each layer, with a ReLU between them: a watcher of a pump
layers = [([[2.0, -1.0], [-1.0, 3.0]], [0.5, -0.25]),
          ([[-1.0, 0.5], [1.0, 2.0]], [3.5, -2.0])]
monitor = englib.network(layers, inputs=["flow", "vibration"], outputs=["normal", "alarm"])


@englib.proved(flow=(0, 1), vibration=(0, 0.3), ensures=lambda y: y.normal > y.alarm)
def answer(flow, vibration):
    return monitor(flow, vibration)


attempt("a normal pump", lambda: answer(0.5, 0.2).largest)
attempt("a strong vibration", lambda: answer(0.5, 0.9).largest)
layers[1][1][0] = 3.0                           # the weights change: the old proof is not used
attempt("after a change of the weights", lambda: answer(0.5, 0.2).largest)
layers[1][1][0] = 3.5

# 3. Common questions
# -------------------------------------------------------------------------------

box = dict(flow=(0, 1), vibration=(0, 0.3))
attempt("near one reading", lambda: englib.same_class(monitor, [0.5, 0.2], 0.1).value)
attempt("trend", lambda: englib.trend(monitor, "vibration", "rises", of=lambda y: y.alarm,
                                      **box).summary)
attempt("in half precision", lambda: englib.close_to(monitor, "binary16", by=0.02, **box).summary)
attempt("errors", lambda: englib.error_rate([True] * 3 + [False] * 997, below=0.01).summary)
attempt("few tests", lambda: englib.few_tests(
    [dict(flow=4, measured=2.55, predicted=2.93)], flow=(2, 10), slopes={"flow": 0.25},
    uncertainty=0.2, max_error=1.2))

# 4. What was done
# ----------------------------------------------------------------------------------

print()
print(englib.report())
