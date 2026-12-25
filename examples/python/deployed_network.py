#!/usr/bin/env python3
"""A property of a small network proved for the program that runs, not for its ideal version. All
data are invented.

The pump monitor of the machine-learning guide (``docs/ml-guide/pump.py``): flow and vibration in,
the scores of "normal" and "alarm" out. The claim: for every flow, and every vibration up to 3
mm/s, the alarm does not win. One ``relu-deployed`` certificate proves it for the scores **as
computed**:

- in ``binary16`` (half precision), whatever the order of the sums;
- in 8-bit integers, with its requantisation and its 32-bit accumulators.

Each certificate holds the network, the arithmetic, the gap to the exact network and a proof tree.
The checker lowers the bound by the gap and proves the stricter claim on the exact network.

- not shown: the same in ``bfloat16`` alone, whose gap is larger than the margin;
- refused: the ``binary16`` proof presented as one for ``bfloat16``, and a claimed gap too small.

Usage:
    python3 deployed_network.py            # build, check, print a summary
    python3 deployed_network.py --write    # also refresh examples/certificates/

Question: Does a property of a neural network still hold once it runs in half precision or in 8-bit
integers?
Topic: How wrong can a computer model be?
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, DeployedMarginError, check, quantize_layer, relu_bounds,
                         relu_deployed_certificate)

sys.path.insert(0, str(ENGLIB_HOME / "docs" / "ml-guide"))
from pump import NET  # noqa: E402

#: The input set: every flow, vibration from 0 to 3 mm/s (0.3 of the scale). The claim: the alarm
#: does not win.
CLAIM = dict(layers=NET, input_low=[0, 0], input_high=[1, F(3, 10)], objective=[-1, 1], bound=0,
             splits=[32, 4])


def quantised(net):
    """The int8 network, with scales from the exact range of each layer on [0, 1]²."""
    layers, scales, scale, zero = [], [], F(1, 255), -128
    for i, (w, b) in enumerate(net):
        lo, hi = relu_bounds(net[:i + 1], [0, 0], [1, 1], [16, 16])
        last = i == len(net) - 1
        step = max(map(abs, lo + hi)) / 127 if last else max(hi) / 255
        step, out_zero = F(round(step * 2 ** 20), 2 ** 20), 0 if last else -128
        layers.append(quantize_layer(w, b, scale, zero, step, out_zero, relu=not last))
        scales.append(step)
        scale, zero = step, out_zero
    return dict(layers=layers, output_scales=scales, input_scale=F(1, 255), input_min=-128,
                input_max=127, rounding="tiesAway")


HALF = relu_deployed_certificate(**CLAIM, fmt="binary16", name="Pump monitor run in binary16")
INT8 = relu_deployed_certificate(**CLAIM, integers=quantised(NET), name="Pump monitor run in int8")
GOOD = {"relu_deployed_binary16": HALF, "relu_deployed_int8": INT8}
BAD = {"relu_deployed_wrong_format": dict(HALF, float={"format": "bfloat16"},
                                          name="The binary16 proof, claimed for bfloat16"),
       "relu_deployed_small_gap": dict(HALF, gap=[0, 0], name="A gap of 0, which is too small")}


def bfloat16_not_shown() -> str:
    """What the producer says of bfloat16 alone."""
    try:
        relu_deployed_certificate(**CLAIM, fmt="bfloat16")
    except DeployedMarginError as e:
        return str(e)
    return ""


def main() -> int:
    for name, c in GOOD.items():
        print(f"{name}: gaps {[round(float(F(g)), 4) for g in c['gap']]}, "
              f"{1 + sum('split' in n for n in c['nodes'])} leaves")
    said = bfloat16_not_shown()
    print(f"bfloat16: {said}")
    ok_all = bool(said)
    results = check(list(GOOD.values()) + list(BAD.values()))
    names = list(GOOD) + [f"(should fail) {k}" for k in BAD]
    for name, res in zip(names, results):
        print(f"{name:44s} {res.verdict if res.ok else 'REFUSED: ' + str(res.error)[:120]}")
        ok_all &= res.ok != name.startswith("(should fail)")
    if "--write" in sys.argv:
        out = ENGLIB_HOME / "examples" / "certificates"
        for prefix, certs in (("valid", GOOD), ("invalid", BAD)):
            for name, c in certs.items():
                (out / f"{prefix}_{name}.json").write_text(json.dumps(c, indent=1) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
