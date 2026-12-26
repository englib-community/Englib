"""Producer of ``net-graph-deployed`` certificates: linear claims on the outputs of a network graph
(convolutions, batch normalisations, residual connections, pooling, activations) **as it runs** in
floating point, for every input of a box.

The search is that of ``net-graph-proof``. The rounding error of each operation is bounded as in
``net-graph-float-bounds``, and carried back with the claim.
"""

from __future__ import annotations

from typing import Sequence

from .neural_net import FORMATS, graph_eval
from .neural_net_graph_float import (_accuracies, _graph_box_float, _library, _precisions,
                                     _run_fields, graph_float_eval)
from .neural_net_graph_proof import _prove

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = ["net_graph_deployed_certificate"]


def net_graph_deployed_certificate(*, nodes: Sequence[dict], input_low: Sequence,
                                   input_high: Sequence, fmt: str = "binary32",
                                   products: str | None = None, output: str | None = None,
                                   subnormals: str = "keep", library: dict | None = None,
                                   objective: Sequence | None = None, bound=None,
                                   claims: Sequence | None = None,
                                   any_of: Sequence | None = None, max_leaves: int = 4096,
                                   name: str | None = None) -> dict:
    """A ``net-graph-deployed`` certificate: the claims hold for every output that the network graph
    may give when it runs in floating point, for every rounding of the model and every order of
    the sums.

    The network, the box, the claims and ``max_leaves`` are given as to
    ``net_graph_proof_certificate``; ``fmt``, ``products``, ``output``, ``subnormals`` and
    ``library`` as to ``graph_float_bounds``. The bounds are on the outputs as computed.

    Raises ``GraphCounterexample`` when the claim is false at an input found, in exact arithmetic
    (one of the results that the model allows) or in one run in ``fmt``; ``ValueError`` when a
    value may overflow, or when no proof is found: the claim may hold by less than the rounding
    errors."""
    prec, lib = _precisions(fmt, products, output, subnormals), _library(library)

    def boxes(ops, lo, hi):
        r = _graph_box_float(ops, lo, hi, prec, lib, whole=True)
        if isinstance(r, str):
            raise ValueError(f"on the input box, {r}")
        return prec, r, _accuracies(lib)

    runs = [(lambda x: graph_eval(nodes, x), "")]
    if all(f in FORMATS for f in (fmt, products or fmt, output or fmt) if f != "exact"):
        runs.append((lambda x: graph_float_eval(nodes, x, fmt, products, output, library),
                     f" as run in {fmt}"))
    return _prove({"kind": "net-graph-deployed",
                   **_run_fields(fmt, products, output, subnormals, library)},
                  nodes, input_low, input_high, objective, bound, claims, any_of, max_leaves, name,
                  runs, boxes)
