#!/usr/bin/env python3
"""Does a pruned, rounded or fused neural network still compute what the original computed?
All data are invented.

A ReLU network 2-8-8-1 with random weights (binary64 numbers, taken exactly) and four copies of
it, as an exporter or an optimiser would make them. Each certificate bounds, for every input in
[-1, 1]², split 8 × 8, the distance between the output of the copy and that of the original at
the same input, both in exact arithmetic:

* pruned: every weight below 0.05 in magnitude set to 0;
* weights and biases rounded to binary32 (single precision);
* weights and biases rounded to 3 decimal digits;
* a batch normalisation after each hidden dense layer (a factor and a shift per output, exact
  fractions) against the network with the normalisations fused into the dense layers: the
  fusion is an exact identity, so the claimed gap is 0 and the checker proves it.

Refused: half the gap of the pruned copy; a gap of 0 for a fused network with one weight changed
by a millionth; a copy with a hidden layer of another width.

The copies run at random inputs stay within the proved gaps (a test of the producer, not a
proof: the proof is the certificate). The bounds are worst cases over the box, by intervals:
they stay above what random inputs show.

Usage:
    python3 relu_equivalence.py            # build, check, print a summary
    python3 relu_equivalence.py --write    # also refresh examples/certificates/

Topic: How wrong can a computer model be?
"""

from __future__ import annotations

import json
import random
import sys
from fractions import Fraction

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, relu_eval
from englib_cert.neural_net_equiv import (batch_norm_affine, fuse_layers, prune_layers,
                                          relu_equivalence, relu_equivalence_certificate,
                                          relu_post_eval, round_layers)

SIZES = (2, 8, 8, 1)
BOX = ([-1, -1], [1, 1])
SPLITS = [8, 8]
#: Weights below this magnitude are pruned.
THRESHOLD = Fraction(1, 20)
#: Decimal digits kept by the decimal rounding.
DIGITS = 3


def network(seed=11):
    """Random weights (binary64 numbers)."""
    rng = random.Random(seed)
    return [([[rng.gauss(0, 1 / m ** 0.5) for _ in range(m)] for _ in range(n)],
             [rng.uniform(-0.1, 0.1) for _ in range(n)]) for m, n in zip(SIZES, SIZES[1:])]


def normalised(net, seed=12):
    """The network with a batch normalisation after each hidden dense layer: invented
    statistics, given as short decimals (``std`` stands for the square root of the variance plus
    epsilon, as the runtime computed it)."""
    rng = random.Random(seed)
    out = []
    for i, (W, b) in enumerate(net):
        if i == len(net) - 1:
            out.append((W, b))
            continue
        n = len(W)
        dec = lambda lo, hi: [Fraction(round(rng.uniform(lo, hi) * 1000), 1000)  # noqa: E731
                              for _ in range(n)]
        scale, shift = batch_norm_affine(gamma=dec(0.5, 1.5), beta=dec(-0.2, 0.2),
                                         mean=dec(-0.3, 0.3), std=dec(0.5, 2))
        out.append((W, b, scale, shift))
    return out


NET = network()
BN = normalised(NET)
COPIES = {"pruned": prune_layers(NET, THRESHOLD),
          "binary32": round_layers(NET, fmt="binary32"),
          "decimal": round_layers(NET, digits=DIGITS)}
GAPS = {k: relu_equivalence(NET, v, *BOX, SPLITS)[0] for k, v in COPIES.items()}
FUSED = fuse_layers(BN)


def cert(first, second, gap=None, name=""):
    """The claim for a pair of networks (by default the gap the checker computes)."""
    return relu_equivalence_certificate(layers=first, layers2=second, input_low=BOX[0],
                                        input_high=BOX[1], splits=SPLITS, gap=gap,
                                        name=f"random 2-8-8-1, {name}")


def changed(net):
    """The network with its first weight increased by a millionth (10⁻⁶ added)."""
    W, b = net[0]
    W = [list(row) for row in W]
    W[0][0] += Fraction(1, 10 ** 6)
    return [(W, b)] + list(net[1:])


def narrower(net):
    """The network without its last hidden neuron (another shape: not covered)."""
    (W1, b1), (W2, b2), (W3, b3) = net
    return [(W1, b1), (W2[:-1], b2[:-1]), ([row[:-1] for row in W3], b3)]


GOOD = {"relu_equivalence_pruned": cert(NET, COPIES["pruned"], name="pruned below 0.05"),
        "relu_equivalence_binary32": cert(NET, COPIES["binary32"],
                                          name="weights rounded to binary32"),
        "relu_equivalence_decimal": cert(NET, COPIES["decimal"],
                                         name="weights rounded to 3 decimal digits"),
        "relu_equivalence_batch_norm_fused": cert(BN, FUSED, [0],
                                                  name="batch normalisation fused")}
BAD = {"relu_equivalence_pruned_tight":
       cert(NET, COPIES["pruned"], [GAPS["pruned"] / 2], name="half the gap of the pruned copy"),
       "relu_equivalence_batch_norm_changed":
       cert(BN, changed(FUSED), [0], name="fused with one weight changed, gap 0 claimed"),
       "relu_equivalence_other_width":
       cert(NET, narrower(NET), [1], name="a copy with 7 hidden neurons in the second layer")}


def main() -> int:
    rng = random.Random(3)
    inputs = [[rng.uniform(-1, 1) for _ in range(2)] for _ in range(300)]
    ok_all = True
    for k, copy in COPIES.items():
        worst = max(abs(relu_eval(copy, x)[0] - relu_eval(NET, x)[0]) for x in inputs)
        print(f"{k:9s} proved gap {float(GAPS[k]):.3e}, largest seen at {len(inputs)} random "
              f"inputs {float(worst):.3e}")
        ok_all &= worst <= GAPS[k]
    same = all(relu_post_eval(BN, x) == relu_eval(FUSED, x) for x in inputs)
    print(f"fused     proved gap 0, outputs equal at the random inputs: {same}")
    ok_all &= same and relu_equivalence(BN, FUSED, *BOX, SPLITS) == [0]
    ok_all &= GAPS["binary32"] < GAPS["decimal"] < GAPS["pruned"]
    print()
    out = ENGLIB_HOME / "examples" / "certificates"
    results = check(list(GOOD.values()) + list(BAD.values()), base=out)
    names = list(GOOD) + [f"(should fail) {k}" for k in BAD]
    for name, res in zip(names, results):
        print(f"{name:50s} {res.verdict if res.ok else 'REFUSED: ' + str(res.error)[:120]}")
        ok_all &= res.ok != name.startswith("(should fail)")
    if "--write" in sys.argv:
        for prefix, certs in (("valid", GOOD), ("invalid", BAD)):
            for name, c in certs.items():
                (out / f"{prefix}_{name}.json").write_text(json.dumps(c) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
