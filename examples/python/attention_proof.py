#!/usr/bin/env python3
"""A small attention block, the part that transformers are made of, proved to keep its answer.

A sequence has three items, each with a signal and a flag. One item is flagged, and the network must
say whether its signal is positive: it has to look at the flags to know which signal to read. Its
one attention head does that: a score for each pair of items is a product of two linear functions of
the inputs, a softmax turns each row of scores into weights, and the weights multiply the items
again. The weights were trained for this example on invented data, and rounded to eighths.

- Interval propagation (``net-graph-bounds``) does not show that the answer stays when each of the
  six numbers moves by at most 0.1: it forgets that the same input enters both sides of a product.
- ``net-graph-proof`` proves it. The checker replaces each product and each entry of the softmax by
  a plane, and computes the constants of the planes itself.
- ``net-graph-deployed`` proves it for the block as it runs in ``binary32``, for an exponential of
  declared accuracy.
- For a change of 0.6 the answer may change, and the producer returns a sequence that shows it.
- refused: the same proof without the planes of the softmax, and the proof for 0.1 claimed for 0.6.

Usage:
    python3 attention_proof.py            # build, check, print a summary
    python3 attention_proof.py --write    # also refresh examples/certificates/

Question: Does a small attention network keep its answer when every number of its input may change a
little?
Topic: How wrong can a computer model be?
"""

from __future__ import annotations

import copy
import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, GraphCounterexample, check, graph_bounds, graph_eval,
                         matmul_nodes, net_graph_deployed_certificate, net_graph_proof_certificate)

#: Items of a sequence, and numbers per item.
ITEMS, SIZE = 3, 2
#: The trained weights, in eighths: queries, keys, values (one row per output) and the read-out.
QUERY, QUERY_BIAS = [["-3/2", "7/8"], ["-3/2", "-1/2"]], ["-11/8", "9/8"]
KEY = [["5/4", "7/4"], ["-3/2", "5/4"]]
VALUE = [["-1/8", "-1/2"], ["-1/8", "-3/2"]]
READ = [1, "27/8"]


def each_item(weights, bias=(0, 0)):
    """The same linear function of every item."""
    return {"op": "sparse", "input": 0, "bias": [b for _ in range(ITEMS) for b in bias],
            "rows": [[[SIZE * t + j, w] for j, w in enumerate(row)]
                     for t in range(ITEMS) for row in weights]}


#: Nodes 1 to 3: queries, keys and values; 4 to 7: the scores Q Kᵀ; 8: their softmax, row by row;
#: 9 to 12: the weighted sums of the values; 13: the residual connection; 14: the read-out.
NODES = [each_item(QUERY, QUERY_BIAS), each_item(KEY), each_item(VALUE),
         *matmul_nodes(4, 1, 2, ITEMS, SIZE, ITEMS, transpose=True),
         {"op": "softmax", "row": ITEMS},
         *matmul_nodes(9, 8, 3, ITEMS, ITEMS, SIZE),
         {"op": "add", "inputs": [12, 0]},
         {"op": "dense", "weights": [READ * ITEMS], "bias": [0]}]

#: Three items (signal, flag): the first one is flagged, and its signal is positive.
INPUT = [F(1, 2), 1, F(-4, 5), 0, F(-2, 5), 0]
EPS, TOO_MUCH = F(1, 10), F(3, 5)
#: The declared accuracy of the exponential: one unit in the last place.
LIBRARY = {"exp": 2}


def box(eps):
    return dict(input_low=[x - eps for x in INPUT], input_high=[x + eps for x in INPUT])


#: The claim: -output <= 0, the answer stays "positive".
CLAIM = dict(nodes=NODES, objective=[-1], bound=0)

GOOD = {
    "net_graph_proof_attention": net_graph_proof_certificate(
        **CLAIM, **box(EPS), name="attention block, every number within 0.1"),
    "net_graph_deployed_attention": net_graph_deployed_certificate(
        **CLAIM, **box(EPS), fmt="binary32", library=LIBRARY,
        name="attention block in binary32, every number within 0.1")}


def without_planes(cert):
    """The same proof, with the softmax known by its range only."""
    cert = copy.deepcopy(cert)
    soft = next(i for i, o in enumerate(cert["nodes"]) if o["op"] == "softmax")
    for step in cert["proof"]:
        for holder in [step] + step.get("backward", []):
            if "slopes" in holder:
                holder["slopes"] = [s for s in holder["slopes"] if s["op"] != soft]
    return cert


WIDE = {k: [str(x) for x in v] for k, v in
        zip(("inputLow", "inputHigh"), box(TOO_MUCH).values())}
BAD = {
    "net_graph_proof_attention_range_only": without_planes(GOOD["net_graph_proof_attention"]),
    "net_graph_proof_attention_wide": {**GOOD["net_graph_proof_attention"], **WIDE}}


def main() -> int:
    b = box(EPS)
    low = float(graph_bounds(NODES, b["input_low"], b["input_high"])[0][0])
    print(f"score of the sequence: {float(graph_eval(NODES, INPUT)[0]):.3f}; intervals, change "
          f"{float(EPS)}: at least {low:.3f}")
    ok_all = low < 0
    try:
        net_graph_proof_certificate(**CLAIM, **box(TOO_MUCH))
        ok_all = False
    except GraphCounterexample as e:
        print(f"change {float(TOO_MUCH)}: the answer changes for "
              f"{[round(float(v), 3) for v in e.input]}")
    results = check(list(GOOD.values()) + list(BAD.values()))
    names = list(GOOD) + [f"(should fail) {k}" for k in BAD]
    for name, res in zip(names, results):
        print(f"{name:52s} {res.verdict if res.ok else 'REFUSED: ' + str(res.error)[:120]}")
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
