#!/usr/bin/env python3
"""How far can an int8 quantised network be from the float network it was made from? All data
are invented.

The ReLU network 2-32-32-1 of ``surrogate_float.py`` (weights stored in binary32, taken
exactly) is the reference. It is quantised the usual way for 8-bit integer inference:
- the input in [-1, 1]² quantised at scale 1/127, zero point 0, to int8, rounded to nearest,
  ties away from zero;
- int8 weights, symmetric per row; int32 biases and accumulators;
- int8 activations, each with a scale stored in binary32 and the zero point -128, ReLU fused
  into the clamp;
- a fixed-point multiplier per row (``M₀ / 2^31``).

The certificate bounds, for every rational input of [-1, 1]² (split 4 × 4), the distance between
the dequantised output of the integer network, run on the quantised input, and the output of
the reference at the same input. It counts the quantisation of the input, of the weights and
biases, the rounding of each requantisation and the saturation of the clamps.

Results:
- the gap proved, and the largest gap seen at random inputs: the network is run in Python,
  exactly, at random inputs of the box (a test of the producer, not a proof; the certificate is
  the proof);
- a coarser output scale for the hidden layers (twice the step) gives a larger gap;
- refused: a claim of half the proved gap.

Combined with a ``relu-float-gap`` certificate for the reference run in float32 (the triangle
inequality), the gap bounds the distance between the int8 network and the float network as run.

Usage:
    python3 quantized_net_gap.py            # build, check, print a summary
    python3 quantized_net_gap.py --write    # also refresh examples/certificates/

Topic: How wrong can a computer model be?
"""

from __future__ import annotations

import json
import random
import struct
import sys
from fractions import Fraction

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, quantize_layer, relu_bounds, relu_eval
from englib_cert.neural_net_quant_gap import (dequantized_eval, quantized_net_gap,
                                              quantized_net_gap_certificate)
from surrogate_float import NET

#: The greatest int8 value.
QMAX = 127
#: Input scale: the box [-1, 1] maps to [-127, 127].
IN_SCALE = Fraction(1, QMAX)
ROUNDING = "tiesAway"
SPLITS = [4, 4]
BOX = ([-1, -1], [1, 1])


def f32(x) -> Fraction:
    """``x`` rounded to binary32, as a runtime stores a scale."""
    return Fraction(struct.unpack("f", struct.pack("f", float(x)))[0])


def quantised(coarse=1):
    """The integer layers and the scale of each layer's output: each activation's scale from
    the exact bounds of the reference on [-1, 1]² (ReLU outputs use the whole range from the
    zero point -128), ``coarse`` times larger for the hidden layers, stored in binary32."""
    layers, scales, scale, zero = [], [], IN_SCALE, 0
    for i, (W, b) in enumerate(NET):
        lo, hi = relu_bounds(NET[:i + 1], *BOX, SPLITS)
        last = i == len(NET) - 1
        top = max(max(abs(v) for v in lo), max(abs(v) for v in hi))
        out_scale = f32(top / QMAX if last else coarse * max(hi) / (2 * QMAX + 1))
        out_zero = 0 if last else -QMAX - 1
        layers.append(quantize_layer(W, b, scale, zero, out_scale, out_zero, relu=not last))
        scales.append(out_scale)
        scale, zero = out_scale, out_zero
    return layers, scales


LAYERS, SCALES = quantised()
COARSE_LAYERS, COARSE_SCALES = quantised(coarse=2)


def gap(layers=LAYERS, scales=SCALES):
    return quantized_net_gap(layers, scales, NET, IN_SCALE, -QMAX - 1, QMAX, *BOX, ROUNDING,
                             splits=SPLITS)


def cert(claim=None, name="int8 2-32-32-1 against its binary32 reference"):
    return quantized_net_gap_certificate(layers=LAYERS, output_scales=SCALES, reference=NET,
                                         input_scale=IN_SCALE, input_min=-QMAX - 1,
                                         input_max=QMAX, input_low=BOX[0], input_high=BOX[1],
                                         rounding=ROUNDING, splits=SPLITS, gap=claim, name=name)


GAP = gap()
GOOD = {"quantized_net_gap_int8": cert()}
BAD = {"quantized_net_gap_int8_tight": cert([GAP[0] / 2])}


def sample(n=3000, seed=11):
    """The largest distance seen at random inputs of the box, the network run exactly."""
    rng = random.Random(seed)
    worst = Fraction(0)
    for _ in range(n):
        x = [Fraction(rng.uniform(-1, 1)) for _ in range(2)]
        y = dequantized_eval(LAYERS, SCALES[-1], x, IN_SCALE, -QMAX - 1, QMAX, ROUNDING)
        worst = max(worst, abs(y[0] - relu_eval(NET, x)[0]))
    return worst


def main() -> int:
    seen = sample()
    coarse = gap(COARSE_LAYERS, COARSE_SCALES)
    print(f"proved gap: {float(GAP[0]):.4g} (output scale {float(SCALES[-1]):.4g})")
    print(f"largest gap at 3000 random inputs: {float(seen):.4g}")
    print(f"hidden scales twice as coarse: proved gap {float(coarse[0]):.4g}")
    ok_all = seen <= GAP[0] < coarse[0]
    results = check(list(GOOD.values()) + list(BAD.values()))
    names = list(GOOD) + [f"(should fail) {k}" for k in BAD]
    for name, res in zip(names, results):
        print(f"{name:50s} {res.verdict if res.ok else 'REFUSED: ' + str(res.error)[:120]}")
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
