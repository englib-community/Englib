#!/usr/bin/env python3
"""A convolutional network read from an ONNX file, and proved where intervals fail. All data are
invented.

The small residual network of ``onnx_import.py`` (convolution, batch normalisation, ReLU, a second
convolution with a residual connection, max pooling, a dense layer; three classes) looks at a 6 x 6
image. The question: does any image whose pixels move by at most a given amount keep its class?

- Interval propagation (``net-graph-bounds``) shows it for a change of 0.05 and not for 0.15: the
  lower bound of the margin falls below 0, although no image in the box changes class.
- ``net-graph-proof`` proves it for 0.15, for both other classes at once. The certificate holds no
  bound: the checker carries each claim back through the network, the residual connection included.
- For 0.5 the claim is false, and the producer returns an image that changes class.
- refused: the proof for 0.15, claimed for 0.5.

Usage:
    python3 cnn_proof.py            # build, check, print a summary
    python3 cnn_proof.py --write    # also refresh examples/certificates/

Question: Does a convolutional network keep its answer when every pixel of an image may change a
little?
Topic: How wrong can a computer model be?
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, GraphCounterexample, check, graph_bounds, graph_eval,
                         net_graph_proof_certificate, onnx_nodes)

NODES, SHAPE = onnx_nodes(ENGLIB_HOME / "examples" / "models" / "small_cnn.onnx")
#: The nominal image: a bright diagonal on a dark background.
IMAGE = [F(int(r == c)) for r in range(6) for c in range(6)]
SCORES = graph_eval(NODES, IMAGE)
TOP = max(range(3), key=lambda k: SCORES[k])
OTHERS = [k for k in range(3) if k != TOP]
#: The change of each pixel that is proved harmless, and one that is not harmless.
EPS, TOO_MUCH = F(3, 20), F(1, 2)


def box(eps):
    """The images within ``eps`` of the nominal one, pixel by pixel, kept in [0, 1]."""
    return dict(input_low=[max(F(0), p - eps) for p in IMAGE],
                input_high=[min(F(1), p + eps) for p in IMAGE])


#: For each other class k: score k - score TOP <= 0.
CLAIMS = [([int(j == k) - int(j == TOP) for j in range(3)], 0) for k in OTHERS]


def interval_margin(eps) -> float:
    """The least margin that interval propagation shows, over the other classes."""
    rows = [[-w for w in c] for c, _ in CLAIMS]
    margin = NODES + [{"op": "dense", "weights": rows, "bias": [0] * len(rows)}]
    b = box(eps)
    return float(min(graph_bounds(margin, b["input_low"], b["input_high"])[0]))


PROOF = net_graph_proof_certificate(nodes=NODES, **box(EPS), claims=CLAIMS,
                                    name=f"ONNX small_cnn, class {TOP} kept, change {float(EPS)}")
WIDE = {k: v if isinstance(v[0], int) else [str(a) for a in v] for k, v in
        (("inputLow", box(TOO_MUCH)["input_low"]), ("inputHigh", box(TOO_MUCH)["input_high"]))}
GOOD = {"net_graph_proof_cnn": PROOF}
BAD = {"net_graph_proof_cnn_wide": dict(PROOF, **WIDE, name=f"The same, change {float(TOO_MUCH)}")}


def changed_image():
    """An image within TOO_MUCH that gets another class."""
    try:
        net_graph_proof_certificate(nodes=NODES, **box(TOO_MUCH), claims=CLAIMS)
    except GraphCounterexample as e:
        return e.input
    return None


def main() -> int:
    print(f"image of shape {SHAPE}: class {TOP}, scores {[round(float(s), 3) for s in SCORES]}")
    for eps in (F(1, 20), EPS):
        print(f"intervals, change {float(eps)}: margin at least {interval_margin(eps):.3f}")
    x = changed_image()
    ok_all = x is not None and interval_margin(EPS) < 0
    if x is not None:
        y = graph_eval(NODES, x)
        now = max(range(3), key=lambda k: y[k])
        print(f"change {float(TOO_MUCH)}: an image gets class {now}")
        ok_all &= now != TOP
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
