#!/usr/bin/env python3
"""What a boosted tree model says about a pump, proved for every input of a box. Invented data.

A small gradient booster is trained here, in plain Python, to predict the wear rate of a pump
bearing from its vibration, its temperature, its load and its age. It has 40 trees of depth 3, and a
program adds them in binary32, as XGBoost does. Three facts are proved, each for every input of a
box and not only for the tested ones:

- in normal operation, the predicted wear stays below a limit (the proof splits the box a few
  times);
- raising the vibration never lowers the prediction: the trees were trained to follow this trend,
  and the checker verifies it tree by tree, so that it also holds after rounding;
- a second model, which votes for "good", "watch" or "stop", always says "stop" when the bearing is
  hot and shakes a lot, even if the load is not measured.

Raising the temperature is another matter: the noise in the data has left a dip in the model, and
the search finds two inputs that show it.

Models saved by the libraries are read by ``read_xgboost`` and ``read_lightgbm``.

Usage:
    python3 tree_ensemble.py            # build, check, print a summary
    python3 tree_ensemble.py --write    # also refresh examples/certificates/

Question: What does a random forest or a boosted tree model do for every input of a range?
Topic: How wrong can a computer model be?
"""

from __future__ import annotations

import copy
import json
import random
import struct
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, TreeCounterexample, TreeEnsemble, check, tree_ensemble_bound,
                         tree_ensemble_proof_certificate)

NAMES = ["vibration (mm/s)", "temperature (deg C)", "load (%)", "age (years)"]
LOW, HIGH = [0, 20, 0, 0], [12, 110, 100, 15]


def f32(v: float) -> float:
    """The nearest binary32 number."""
    return struct.unpack("<f", struct.pack("<f", v))[0]


def sample(rng, n):
    """Invented measurements: the inputs and the wear."""
    rows = [[f32(rng.uniform(a, b)) for a, b in zip(LOW, HIGH)] for _ in range(n)]
    wear = [0.3 * v + (0.05 * (t - 70) if t > 70 else 0) + 0.004 * q + 0.05 * a * (v > 6)
            + rng.gauss(0, 0.25) for v, t, q, a in rows]
    return rows, wear


def grow(rows, res, depth, up, lo=-1e9, hi=1e9, rate=0.2):
    """A regression tree for the residuals ``res``, never decreasing in the inputs ``up``."""
    def mean(idx):
        return min(max(sum(res[i] for i in idx) / len(idx), lo), hi)
    idx = range(len(rows))
    best = None
    for j in range(len(rows[0])) if depth else ():
        order = sorted(idx, key=lambda i: rows[i][j])
        for p in range(1, 12):
            cut = rows[order[p * len(order) // 12]][j]
            a, b = [i for i in idx if rows[i][j] < cut], [i for i in idx if rows[i][j] >= cut]
            if min(len(a), len(b)) < 8 or (j in up and mean(a) > mean(b)):
                continue
            gain = len(a) * mean(a) ** 2 + len(b) * mean(b) ** 2
            if best is None or gain > best[0]:
                best = gain, j, cut, a, b
    if best is None:
        return f32(rate * mean(idx))
    _, j, cut, a, b = best
    mid = (mean(a) + mean(b)) / 2
    ends = ((lo, mid), (mid, hi)) if j in up else ((lo, hi), (lo, hi))
    left, right = (grow([rows[i] for i in s], [res[i] for i in s], depth - 1, up, *e, rate)
                   for s, e in zip((a, b), ends))
    return j, cut, False, left, right


def value(tree, x):
    while isinstance(tree, tuple):
        tree = tree[3] if x[tree[0]] < tree[1] else tree[4]
    return tree


def boost(rows, targets, n, depth, up=()):
    """One output: ``n`` trees fitted in turn to what is left of the targets."""
    left, trees = list(targets), []
    for _ in range(n):
        trees.append(grow(rows, left, depth, up))
        left = [r - value(trees[-1], x) for r, x in zip(left, rows)]
    return trees


ROWS, WEAR = sample(random.Random(7), 400)
WEAR_MODEL = TreeEnsemble(
    n_inputs=4, trees=[(0, t) for t in boost(ROWS, WEAR, 40, 3, up=(0,))], base=[0],
    comparison="<", format="binary32", input_format="binary32", name="pump bearing, wear rate")
STATES = [lambda w: w < 2, lambda w: 2 <= w < 3.5, lambda w: w >= 3.5]
STATE_MODEL = TreeEnsemble(
    n_inputs=4, base=[0, 0, 0], comparison="<", format="binary32", input_format="binary32",
    trees=[(c, t) for c, s in enumerate(STATES)
           for t in boost(ROWS, [float(s(w)) for w in WEAR], 8, 3)],
    name="pump bearing: good, watch or stop")

#: Normal operation, and a hot bearing that shakes (its load may be unknown).
NORMAL = [0, 20, 20, 0], [4, 65, 80, 10]
ALARM = [10, 95, 0, 5], [12, 110, 100, 15]

BOUND, REACHED, WORST = tree_ensemble_bound(WEAR_MODEL, *NORMAL)
LIMIT = F(-(-BOUND * 100 // 1), 100)
NORMAL_CERT = tree_ensemble_proof_certificate(
    WEAR_MODEL, *NORMAL, claims=[{"output": 0, "bound": LIMIT}])
TREND = tree_ensemble_proof_certificate(
    WEAR_MODEL, LOW, HIGH, trends=[{"input": 0, "direction": "up"}],
    name="pump bearing, wear never falls when the vibration rises")
STOP = tree_ensemble_proof_certificate(
    STATE_MODEL, *ALARM, claims=[{"wins": 2}], may_be_missing=[2])


def edited(cert, name, change):
    c = copy.deepcopy(cert)
    c["name"] = name
    change(c)
    return c


GOOD = {"tree_ensemble_proof_bound": NORMAL_CERT, "tree_ensemble_proof_trend": TREND,
        "tree_ensemble_proof_stop": STOP}
BAD = {
    "tree_ensemble_proof_bound_too_low": edited(
        NORMAL_CERT, "a limit below a value that the model reaches",
        lambda c: c["claims"][0].update(bound=float(round(REACHED, 2)) - 0.01)),
    "tree_ensemble_proof_no_splits": edited(
        NORMAL_CERT, "a true claim whose proof was left out",
        lambda c: c["claims"][0].pop("proof")),
    "tree_ensemble_proof_temperature": edited(
        TREND, "wear never falls when the temperature rises (false)",
        lambda c: c["trends"][0].update(input=1)),
    "tree_ensemble_proof_bad_cut": edited(
        STOP, "a tree that names a threshold that does not exist",
        lambda c: c["trees"][0]["nodes"][0].__setitem__(1, 999)),
}


def main() -> int:
    print(f"normal operation: wear at most {float(BOUND):.4f}, reached at "
          f"{[round(float(v), 2) for v in WORST]}; {len(NORMAL_CERT['claims'][0]['proof'])} nodes "
          "in the proof")
    try:
        tree_ensemble_proof_certificate(WEAR_MODEL, LOW, HIGH,
                                        trends=[{"input": 1, "direction": "up"}])
        print("the temperature follows the trend too")
    except TreeCounterexample as e:
        print(f"temperature: {e}\n")
    results = check(list(GOOD.values()) + list(BAD.values()))
    names = list(GOOD) + [f"(should fail) {k}" for k in BAD]
    ok_all = True
    for name, res in zip(names, results):
        print(f"{name:50s} {res.verdict if res.ok else 'REFUSED: ' + str(res.error)}")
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
