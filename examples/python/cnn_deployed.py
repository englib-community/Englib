#!/usr/bin/env python3
"""A convolutional network proved as it runs, in half precision. All data are invented.

The network, the image and the question are those of ``cnn_proof.py``: does any image whose pixels
move by at most a given amount keep its class? There the scores are exact numbers. A device rounds
every product and every sum, in an order that depends on its library. Here the claim is about the
scores **as computed**.

- Interval propagation with rounding (``net-graph-float-bounds``) does not show it for a change of
  0.12 in ``binary16``.
- ``net-graph-deployed`` proves it: the checker bounds the rounding error of each operation, and
  carries it back with the claim.
- With the sums in ``binary32`` and each output stored in ``bfloat16``, as many accelerators run
  networks, it is proved for a change of 0.05.
- refused: the ``binary16`` proof presented as one for ``bfloat16``, whose rounding is 8 times
  coarser.

Usage:
    python3 cnn_deployed.py            # build, check, print a summary
    python3 cnn_deployed.py --write    # also refresh examples/certificates/

Question: Does a convolutional network keep its answer once it runs in half precision?
Topic: How wrong can a computer model be?
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from cnn_proof import CLAIMS, NODES, box
from englib_cert import ENGLIB_HOME, check, graph_float_bounds, net_graph_deployed_certificate

#: The change of each pixel proved harmless in binary16, and with outputs stored in bfloat16.
EPS, EPS_MIXED = F(3, 25), F(1, 20)


def interval_margin(eps, fmt) -> float:
    """The least margin that interval propagation with rounding shows, over the other classes."""
    rows = [[-w for w in c] for c, _ in CLAIMS]
    margin = NODES + [{"op": "dense", "weights": rows, "bias": [0] * len(rows)}]
    b = box(eps)
    return float(min(graph_float_bounds(margin, b["input_low"], b["input_high"], fmt=fmt)[0]))


HALF = net_graph_deployed_certificate(
    nodes=NODES, **box(EPS), claims=CLAIMS, fmt="binary16",
    name=f"ONNX small_cnn in binary16, class kept, change {float(EPS)}")
MIXED = net_graph_deployed_certificate(
    nodes=NODES, **box(EPS_MIXED), claims=CLAIMS, fmt="binary32", products="exact",
    output="bfloat16",
    name=f"ONNX small_cnn, sums in binary32, outputs in bfloat16, change {float(EPS_MIXED)}")
GOOD = {"net_graph_deployed_binary16": HALF, "net_graph_deployed_mixed": MIXED}
BAD = {"net_graph_deployed_bfloat16": dict(HALF, format="bfloat16",
                                           name="The binary16 proof, claimed for bfloat16")}


def main() -> int:
    margin = interval_margin(EPS, "binary16")
    print(f"intervals in binary16, change {float(EPS)}: margin at least {margin:.3f}")
    ok_all = margin < 0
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
