#!/usr/bin/env python3
"""Bounds on the outputs of an 8-bit quantised network, as it runs in integer arithmetic. All
data are invented.

The ReLU network 2-32-32-1 of ``surrogate_float.py``, quantised the usual way for 8-bit integer
inference:
- int8 weights, symmetric per row;
- int32 biases and accumulators;
- int8 activations with zero points;
- a fixed-point multiplier per row (``M₀ / 2^31``), with requantisation rounded to nearest, ties
  away from zero;
- ReLU fused into the clamp.

The inputs are integers in [-127, 127] (the box [-1, 1]² at scale 1/127), split 4 × 4.
Integer arithmetic is exact, so the certificate bounds the deployed network itself, with no
rounding model.

Results:
- the integer outputs stay within the claimed bounds. The quantised network is run in Python at
  every one of the 255² integer inputs: a test of the producer, not a proof; the certificate is
  the proof;
- refused: bounds tighter than the network allows, and 16-bit accumulators, which may overflow.

Usage:
    python3 quantized_net.py            # build, check, print a summary
    python3 quantized_net.py --write    # also refresh examples/certificates/

Question: Do the outputs of an int8 neural network stay within bounds for every input?
Topic: How wrong can a computer model be?
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, check, quantize_layer, quantized_bounds, quantized_eval,
                         quantized_net_bounds_certificate, relu_bounds)
from surrogate_float import NET

#: The int8 range: 127 is its greatest value.
QMAX = 127
#: Input scale: the box [-1, 1] maps to [-127, 127].
IN_SCALE = Fraction(1, QMAX)
ROUNDING = "tiesAway"
SPLITS = [4, 4]
BOX = ([-QMAX, -QMAX], [QMAX, QMAX])


def quantised():
    """The integer layers: each activation's scale from the exact bounds of the float network
    on [-1, 1]² (ReLU outputs use the whole range from the zero point -128)."""
    layers, scale, zero = [], IN_SCALE, 0
    for i, (W, b) in enumerate(NET):
        lo, hi = relu_bounds(NET[:i + 1], [-1, -1], [1, 1], [4, 4])
        last = i == len(NET) - 1
        top = max(max(abs(v) for v in lo), max(abs(v) for v in hi))
        out_scale = top / QMAX if last else max(hi) / (2 * QMAX + 1)
        out_zero = 0 if last else -QMAX - 1
        layers.append(quantize_layer(W, b, scale, zero, out_scale, out_zero,
                                     relu=not last))
        scale, zero = out_scale, out_zero
    return layers, scale


LAYERS, OUT_SCALE = quantised()


def cert(low=None, high=None, bits=None, name="int8 2-32-32-1"):
    return quantized_net_bounds_certificate(layers=LAYERS, input_low=BOX[0], input_high=BOX[1],
                                            rounding=ROUNDING, splits=SPLITS,
                                            accumulator_bits=bits, output_low=low,
                                            output_high=high, name=name)


LO, HI = quantized_bounds(LAYERS, *BOX, ROUNDING, SPLITS)
GOOD = {"quantized_net_bounds_int8": cert()}
BAD = {"quantized_net_bounds_int8_tight": cert([LO[0] + 1], [HI[0] - 1]),
       "quantized_net_bounds_int8_acc16": cert([-128], [127], bits=16,
                                               name="int8 2-32-32-1, 16-bit accumulators")}


def main() -> int:
    outs = [quantized_eval(LAYERS, [a, b], ROUNDING)[0]
            for a in range(-QMAX, QMAX + 1) for b in range(-QMAX, QMAX + 1)]
    print(f"proved bounds: {LO[0]} to {HI[0]} (scale {float(OUT_SCALE):.4g}: "
          f"{float(LO[0] * OUT_SCALE):.4f} to {float(HI[0] * OUT_SCALE):.4f})")
    print(f"all {len(outs)} integer inputs run: {min(outs)} to {max(outs)}")
    ok_all = LO[0] <= min(outs) and max(outs) <= HI[0]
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
