#!/usr/bin/env python3
"""An 8-bit convolutional network as a microcontroller runs it: proved to keep its answer, in
integers, under the rounding rule of the runtime. All data are invented.

The network of ``examples/models/digits_cnn.json`` (a convolution with ReLU6, a depthwise and a
pointwise convolution with a residual connection, an average pooling, a second convolution, a dense
layer) reads the digit of an 8 x 8 image. It is quantised in the usual way: int8 weights with a scale
per channel, int32 sums, int8 activations. The question: does any image whose pixels move by a few
steps of the 8-bit scale keep its class?

- ``quantized-graph-proof`` proves it for the integers that the device runs, for the rounding of
  LiteRT for Microcontrollers and for the formula of ONNX. No 32-bit sum overflows.
- The runtimes do not agree to the last bit: over some images, the outputs under one rounding and
  under two are compared.
- An outcome recorded on the device goes into the certificate, and the checker reproduces it.
- refused: the certificate made for one rounding rule, claimed for the other (the recorded output
  differs); 16-bit accumulators, which may overflow; the proof for a small change, claimed for a
  large one.

Usage:
    python3 integer_cnn.py            # build, check, print a summary
    python3 integer_cnn.py --write    # also refresh examples/certificates/

Question: Does an 8-bit network on a microcontroller keep its answer when every pixel may change a
little?
Topic: How wrong can a computer model be?
"""

from __future__ import annotations

import json
import random
import sys

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, IntGraphCounterexample, check, int_graph_eval,
                         quantize_graph, quantized_graph_proof_certificate)

NODES = json.loads((ENGLIB_HOME / "examples" / "models" / "digits_cnn.json").read_text())["nodes"]
#: The digits 0 to 9 of ``examples/models/make_digits_cnn.py``, 7 rows of 5 pixels each.
FONT = ["01110 10001 10011 10101 11001 10001 01110", "00100 01100 00100 00100 00100 00100 01110",
        "01110 10001 00001 00010 00100 01000 11111", "11111 00010 00100 00010 00001 10001 01110",
        "00010 00110 01010 10010 11111 00010 00010", "11111 10000 11110 00001 00001 10001 01110",
        "00110 01000 10000 11110 10001 10001 01110", "11111 00001 00010 00100 01000 01000 01000",
        "01110 10001 10001 01110 10001 10001 01110", "01110 10001 10001 01111 00001 00010 01100"]
SINGLE, DOUBLE = "litert-single-rounding-2.18", "litert-double-rounding-2.18"
ONNX = "onnx-qlinear-10"
#: The changes of a pixel, in steps of the 8-bit scale: proved harmless, and too large.
STEPS, TOO_MANY = 3, 60
QMIN, QMAX = -128, 127


def image(rng):
    """A digit moved and dimmed at random, with noise: its pixels in [0, 1], and the digit."""
    k, down, right = rng.randrange(10), rng.randrange(2), rng.randrange(4)
    light = rng.uniform(0.6, 1)
    x = [[rng.gauss(0, 0.12) for _ in range(8)] for _ in range(8)]
    for r, row in enumerate(FONT[k].split()):
        for c, pixel in enumerate(row):
            x[down + r][right + c] += light * int(pixel)
    return [min(1.0, max(0.0, v)) for row in x for v in row], k


RNG = random.Random(1)
IMAGES = [image(RNG) for _ in range(60)]
NETS = {law: quantize_graph(NODES, inputs=[x for x, _ in IMAGES[:30]], law=law)
        for law in (SINGLE, DOUBLE, ONNX)}


def integers(law, x):
    """The 8-bit input of the network under ``law`` for the image ``x``."""
    q = NETS[law]
    return [min(QMAX, max(QMIN, round(v / float(q["inputScale"])) + q["inputZero"])) for v in x]


def outputs(law):
    """The integer outputs for all the images."""
    return [int_graph_eval(NETS[law]["nodes"], integers(law, x)) for x, _ in IMAGES]


OUT = {law: outputs(law) for law in NETS}


def keep(law, k, steps):
    """The box around image ``k``, and the claims that its class stays the same: for each other
    class, its score is at least one below."""
    x, y = integers(law, IMAGES[k][0]), OUT[law][k]
    top = y.index(max(y))
    claims = [([int(j == other) - int(j == top) for j in range(10)], -1)
              for other in range(10) if other != top]
    return dict(nodes=NETS[law]["nodes"], input_low=[max(QMIN, v - steps) for v in x],
                input_high=[min(QMAX, v + steps) for v in x], claims=claims)


#: The image of the certificates: one whose outputs differ under the two roundings of LiteRT.
IMAGE = next(k for k in range(len(IMAGES)) if OUT[SINGLE][k] != OUT[DOUBLE][k])


def proof(law):
    return quantized_graph_proof_certificate(
        **keep(law, IMAGE, STEPS), samples=[(integers(law, IMAGES[IMAGE][0]), OUT[law][IMAGE])],
        name=f"digits, image {IMAGE}: class kept, change of {STEPS} steps, {law}")


GOOD = {"quantized_graph_proof_cnn": proof(SINGLE), "quantized_graph_proof_cnn_onnx": proof(ONNX)}


def changed(cert, name, node=None, **fields):
    """A copy of a certificate, renamed, with other fields, or other fields of some of its nodes."""
    out = json.loads(json.dumps(cert))
    out["name"] = name
    if node is None:
        out.update(fields)
    else:
        for o in out["nodes"]:
            if node(o):
                o.update(fields)
    return out


MAIN = GOOD["quantized_graph_proof_cnn"]
WIDE = keep(SINGLE, IMAGE, TOO_MANY)
BAD = {
    "quantized_graph_proof_cnn_other_law": changed(
        MAIN, "The same integers under two roundings", lambda o: o.get("law") == SINGLE, law=DOUBLE),
    "quantized_graph_proof_cnn_acc16": changed(
        MAIN, "The same with 16-bit sums", lambda o: o["op"] in ("conv2d", "dense"),
        accumulatorBits=16),
    "quantized_graph_proof_cnn_wide": changed(
        MAIN, f"The same, change of {TOO_MANY} steps", inputLow=WIDE["input_low"],
        inputHigh=WIDE["input_high"], proof=[{"backward": [{}] * len(WIDE["claims"])}])}


def changed_image():
    """An image within ``TOO_MANY`` steps that gets another class, and its outputs."""
    try:
        quantized_graph_proof_certificate(**WIDE, max_leaves=1)
    except IntGraphCounterexample as e:
        return e.input, e.output
    except ValueError:
        pass
    return None


def main() -> int:
    for law, ys in OUT.items():
        right = sum(y.index(max(y)) == k for y, (_, k) in zip(ys, IMAGES))
        print(f"{law:30s} {right} of {len(IMAGES)} images right")
    differ = sum(a != b for a, b in zip(OUT[SINGLE], OUT[DOUBLE]))
    print(f"one rounding or two: other outputs on {differ} of {len(IMAGES)} images")
    digit = OUT[SINGLE][IMAGE].index(max(OUT[SINGLE][IMAGE]))
    found = changed_image()
    ok_all = differ > 0 and found is not None
    if found is not None:
        y = found[1]
        print(f"change of {TOO_MANY} steps: an image of the {digit} is read as "
              f"{y.index(max(y))}")
        ok_all &= y.index(max(y)) != digit or sorted(y)[-1] == sorted(y)[-2]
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
