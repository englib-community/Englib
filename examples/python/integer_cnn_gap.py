#!/usr/bin/env python3
"""How far can an 8-bit network with convolutions be from the network it was made from? All data
are invented.

The network of ``examples/models/digits_small.json`` (a convolution with ReLU and a dense layer)
reads the digit of an 8 x 8 image. Its 8-bit version runs with the rounding rule of LiteRT for
Microcontrollers. Each pixel of an image may change by 0.02, to any real number.

- ``quantized-net-gap`` bounds the gap between the two for every such image: the rounding of the
  pixels, of the weights and of each layer, and the saturation. It also bounds what each other digit
  may gain on the right one from the original network to the integer one.
- ``net-graph-proof`` proves that the original prefers the right digit by more than that. So the
  integer network gives the same digit for every such image, though no property was proved of it.
- The largest gap found by trying images is compared with the bound.
- refused: half of the gap; a wrong zero point of the outputs; a wider box with the same gaps.

Usage:
    python3 integer_cnn_gap.py            # build, check, print a summary
    python3 integer_cnn_gap.py --write    # also refresh examples/certificates/

Question: How far can an 8-bit network be from the original, and does it keep its answers?
Topic: How wrong can a computer model be?
"""

from __future__ import annotations

import json
import random
import sys
from fractions import Fraction

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, check, graph_eval, int_graph_eval,
                         net_graph_proof_certificate, quantize_graph,
                         quantized_graph_gap_certificate)
from integer_cnn import IMAGES, SINGLE

NODES = json.loads((ENGLIB_HOME / "examples" / "models" / "digits_small.json").read_text())["nodes"]
Q = quantize_graph(NODES, inputs=[x for x, _ in IMAGES[:30]], law=SINGLE)
QMIN, QMAX = -128, 127
#: The image, and the change of a pixel.
IMAGE, CHANGE, WIDER = 0, Fraction(1, 50), Fraction(1, 10)
X, DIGIT = [Fraction(round(v, 3)).limit_denominator(1000) for v in IMAGES[IMAGE][0]], \
    IMAGES[IMAGE][1]
OTHERS = [k for k in range(10) if k != DIGIT]


def box(change):
    return ([max(Fraction(0), v - change) for v in X], [min(Fraction(1), v + change) for v in X])


NET = {"nodes": Q["nodes"], "reference": Q["reference"], "tensors": Q["tensors"],
       "input_scale": Q["inputScale"], "input_zero": Q["inputZero"]}


def integers(x):
    """The quantised image."""
    return [min(QMAX, max(QMIN, round(v / Q["inputScale"]) + Q["inputZero"])) for v in x]


def recorded(x):
    q = integers(x)
    return q, int_graph_eval(Q["nodes"], q)


LOW, HIGH = box(CHANGE)
GAP = quantized_graph_gap_certificate(
    **NET, input_low=LOW, input_high=HIGH, margins=[(DIGIT, k) for k in OTHERS],
    samples=[recorded(X)], name=f"8-bit digits against the original, change of {float(CHANGE)}")
#: The original prefers the right digit to each other one by more than the bound of its margin.
KEEP = net_graph_proof_certificate(
    nodes=Q["reference"], input_low=LOW, input_high=HIGH,
    claims=[([int(j == m["other"]) - int(j == DIGIT) for j in range(10)],
             -Fraction(str(m["bound"])) - Fraction(1, 1000)) for m in GAP["margins"]],
    name="The original network prefers the digit by more than the gap")
GOOD = {"quantized_net_gap_cnn": GAP, "net_graph_proof_margin_above_gap": KEEP}


def changed(name, **fields):
    return {**json.loads(json.dumps(GAP)), "name": name, **fields}


BAD = {
    "quantized_net_gap_cnn_tight": changed("Half of the gap", gap=[g / 2 for g in GAP["gap"]]),
    "quantized_net_gap_cnn_zero": changed(
        "A wrong zero point of the outputs", tensors=[
            *GAP["tensors"][:-1], dict(GAP["tensors"][-1], zero=GAP["tensors"][-1]["zero"] + 2)]),
    "quantized_net_gap_cnn_wide": changed(
        "The same gaps for a wider box", inputLow=[float(v) for v in box(WIDER)[0]],
        inputHigh=[float(v) for v in box(WIDER)[1]])}


def largest(n=400, seed=3):
    """The largest gap found by trying images: random ones, then changes that make it larger."""
    rng = random.Random(seed)

    def gap(x):
        u = [Q["outputScale"] * (v - Q["outputZero"]) for v in recorded(x)[1]]
        return max(abs(float(a - b)) for a, b in zip(u, graph_eval(Q["reference"], x)))

    def pixel(j):
        return LOW[j] + (HIGH[j] - LOW[j]) * Fraction(rng.randrange(1001), 1000)
    x = X
    best = gap(x)
    for t in range(n):
        y = [pixel(j) if t < n // 4 or rng.random() < 0.1 else v for j, v in enumerate(x)]
        g = gap(y)
        if g > best:
            x, best = y, g
    return best


def main() -> int:
    top, seen = max(GAP["gap"]), largest()
    y = graph_eval(Q["reference"], X)
    print(f"digit {DIGIT}: outputs from {float(min(y)):.1f} to {float(max(y)):.1f}, a "
          f"step of the integer output is {float(Q['outputScale']):.3f}")
    print(f"gap proved: {top:.3f}; largest found: {seen:.3f}; ratio {top / seen:.1f}")
    gain = max(m["bound"] for m in GAP["margins"])
    lead = float(y[DIGIT] - max(y[k] for k in OTHERS))
    print(f"another digit gains at most {gain:.3f}; at the centre the digit leads by {lead:.2f}")
    ok_all = seen <= top and lead > gain
    results = check(list(GOOD.values()) + list(BAD.values()))
    names = list(GOOD) + [f"(should fail) {k}" for k in BAD]
    for name, res in zip(names, results):
        print(f"{name:50s} {res.verdict if res.ok else 'REFUSED: ' + str(res.error)[:140]}")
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
