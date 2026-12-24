#!/usr/bin/env python3
"""Certificates for a network read from an ONNX file. All data are invented.

``examples/models/small_cnn.onnx`` holds a small residual CNN in float32: a 3 × 3 convolution
with a batch normalisation and a ReLU, a second convolution added to its input (the residual),
a ReLU, a 2 × 2 max pooling, and a dense layer to three class scores
(``examples/models/make_small_cnn.py`` wrote it with the ``onnx`` package). ``onnx_nodes`` reads
it without that package: the float32 weights become exact fractions, so the certificates are
about the network the file holds (the batch normalisation folded, see ``onnx_net``).

A dense node is appended for the margin between the class of an image and the runner-up.

Results:
- accepted: ``net-graph-bounds``, the margin stays above 0 for every image within EPS of the
  nominal one in each pixel, so none of them changes the class;
- accepted: ``net-graph-slopes``, a Lipschitz bound of the margin over all images within EPS;
- refused: the margin above 0 within EPS_BIG, which interval propagation cannot show.

Usage:
    python3 onnx_import.py            # build, check, print a summary
    python3 onnx_import.py --write    # also refresh examples/certificates/

Question: Can I check a network exported to ONNX without trusting the exporter?
Topic: How wrong can a computer model be?
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, check, graph_bounds, graph_eval,
                         net_graph_bounds_certificate, net_graph_slopes_certificate, onnx_nodes)

MODEL = ENGLIB_HOME / "examples" / "models" / "small_cnn.onnx"
#: The perturbation shown harmless, and one too large for this proof.
EPS = Fraction(1, 50)
EPS_BIG = Fraction(1, 10)

NODES, SHAPE = onnx_nodes(MODEL)
#: The nominal image: a bright diagonal on a dark background.
X0 = [Fraction(1) if r == c else Fraction(0) for r in range(6) for c in range(6)]
SCORES = graph_eval(NODES, X0)
TOP = max(range(3), key=lambda k: SCORES[k])
NEXT = max((k for k in range(3) if k != TOP), key=lambda k: SCORES[k])
MARGIN = NODES + [{"op": "dense", "input": len(NODES),
                   "weights": [[1 if k == TOP else -1 if k == NEXT else 0 for k in range(3)]],
                   "bias": [0]}]


def box(eps):
    return ([max(Fraction(0), a - eps) for a in X0], [min(Fraction(1), a + eps) for a in X0])


LO, HI = graph_bounds(MARGIN, *box(EPS))
GOOD = {"net_graph_bounds_onnx_cnn": net_graph_bounds_certificate(
            nodes=MARGIN, input_low=box(EPS)[0], input_high=box(EPS)[1], output_low=[0],
            name=f"ONNX small_cnn, margin of class {TOP}, perturbation {EPS}"),
        "net_graph_slopes_onnx_cnn": net_graph_slopes_certificate(
            nodes=MARGIN, input_low=box(EPS)[0], input_high=box(EPS)[1], lipschitz=True,
            name=f"ONNX small_cnn, Lipschitz bound of the margin, perturbation {EPS}")}
BAD = {"net_graph_bounds_onnx_cnn_eps": net_graph_bounds_certificate(
           nodes=MARGIN, input_low=box(EPS_BIG)[0], input_high=box(EPS_BIG)[1],
           output_low=[0], output_high=[100],
           name=f"ONNX small_cnn, margin of class {TOP}, perturbation {EPS_BIG}")}


def main() -> int:
    print(f"read {MODEL.name}: input {SHAPE}, operations {[n['op'] for n in NODES]}")
    print(f"scores at the image: {[round(float(s), 4) for s in SCORES]}, class {TOP}")
    print(f"proved margin over {class_box(EPS)}: {float(LO[0]):.4f} to {float(HI[0]):.4f}")
    big = graph_bounds(MARGIN, *box(EPS_BIG))[0][0]
    print(f"interval lower bound of the margin for {EPS_BIG}: {float(big):.4f}")
    ok_all = LO[0] > 0 > big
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


def class_box(eps):
    return f"the images within {eps} of the nominal one"


if __name__ == "__main__":
    sys.exit(main())
