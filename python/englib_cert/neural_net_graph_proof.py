"""Producer of ``net-graph-proof`` certificates: linear claims on the outputs of a network graph
(convolutions, batch normalisations, residual connections, pooling, activations), for every input of
a box, with a proof by case splits and backward linear bounds that the checker computes again.
"""

from __future__ import annotations

from fractions import Fraction
from typing import Sequence

from .neural_net import _exact, _expand, _lit, graph_eval

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = ["GraphCounterexample", "matmul_nodes", "net_graph_proof_certificate"]


class GraphCounterexample(ValueError):
    """What ``net_graph_proof_certificate`` was asked to prove is false: the input ``input`` (exact
    fractions, in the box) gives an output that breaks it. The output is computed exactly, except
    the smooth functions, which are computed in floating point."""

    def __init__(self, x: Sequence[Fraction], message: str):
        self.input = list(x)
        super().__init__(message)


def matmul_nodes(first: int, a: int, b: int, rows: int, inner: int, columns: int,
                 transpose: bool = False) -> list[dict]:
    """The four nodes of a matrix product ``C = A B`` of two nodes, ``C_ik = Σ_j A_ij B_jk``, when
    the next node of the graph has the index ``first``: node ``a`` holds the ``rows × inner`` matrix
    ``A`` row by row, and node ``b`` the ``inner × columns`` matrix ``B`` (its transpose, row by
    row, with ``transpose``). Two nodes copy the entries, then a ``mul`` and a sum; the last one, of
    index ``first + 3``, is ``C`` row by row."""
    ijk = [(i, k, j) for i in range(rows) for k in range(columns) for j in range(inner)]
    zero = [0] * len(ijk)
    return [
        {"op": "sparse", "input": a, "rows": [[[i * inner + j, 1]] for i, k, j in ijk],
         "bias": zero},
        {"op": "sparse", "input": b, "bias": zero,
         "rows": [[[k * inner + j if transpose else j * columns + k, 1]] for i, k, j in ijk]},
        {"op": "mul", "inputs": [first, first + 1]},
        {"op": "sparse", "input": first + 2, "bias": [0] * (rows * columns),
         "rows": [[[r * inner + j, 1] for j in range(inner)] for r in range(rows * columns)]}]


def _dot(c, v):
    return sum((a * b for a, b in zip(c, v)), Fraction(0))


def _prove(head, nodes, input_low, input_high, objective, bound, claims, any_of, max_leaves, name,
           runs, boxes=None, hints=None):
    """A certificate that starts with ``head``. ``runs``: pairs of a function that evaluates the
    network and of what to say of it, to test inputs that look like counterexamples. ``boxes`` of
    the expanded operations and the input box: the ``run`` of ``_graph_backward.search``. ``hints``:
    those of ``net_graph_proof_certificate``."""
    from ._graph_backward import Graph, follow, search

    if (objective is None) != (bound is None):
        raise ValueError("objective, bound: give both or neither")
    lo = [_exact(a) for a in input_low]
    hi = [_exact(a) for a in input_high]
    cls = ([] if objective is None else [(objective, bound)]) + list(claims or [])
    if (any_of is None) == (not cls):
        raise ValueError("give objective and bound, claims, or any_of (which replaces the others)")
    cls = [([_exact(a) for a in c], _exact(d)) for c, d in cls]
    ops = _expand(nodes, len(lo))
    anys = []
    for i, cl in enumerate(any_of or []):
        if not {"bound"} < set(cl) <= {"objective", "inputs", "bound", "strict"} or not (
                {"objective", "inputs"} & set(cl)):
            raise ValueError(f"any_of[{i}]: give bound, with objective, inputs or both "
                             "(and strict if it is)")
        anys.append(([_exact(v) for v in cl.get("inputs", [])],
                     [_exact(v) for v in cl.get("objective", [])], _exact(cl["bound"]),
                     bool(cl.get("strict", False))))

    def test(point):
        x = [min(max(Fraction(float(a)).limit_denominator(10 ** 9), l), u)
             for a, l, u in zip(point, lo, hi)]
        for run_, how in runs:
            _broken(x, run_(x), how)

    def _broken(x, y, how):
        if anys:
            vals = [(_dot(a, x) + _dot(c, y), d, strict) for a, c, d, strict in anys]
            if not any(v < d or (v == d and not strict) for v, d, strict in vals):
                raise GraphCounterexample(x, f"no claim of any_of holds{how} for the "
                                             f"input {[float(a) for a in x]}")
        for i, (c, d) in enumerate(cls):
            v = _dot(c, y)
            if v > d:
                raise GraphCounterexample(
                    x, f"the claim is false{how}: the input {[float(a) for a in x]} gives "
                       f"objective · output = {float(v)} > {float(d)}"
                       + (f" (claim {i})" if len(cls) > 1 else ""))

    if hints is None:
        proof = search(ops, lo, hi, cls, anys, max_leaves, test, boxes and boxes(ops, lo, hi))
    else:
        def rest(S, tree):
            steps = search(ops, S.lo, S.hi, cls, anys, max_leaves, test, graph=S, hints=tree)
            if steps is None:
                raise ValueError("no proof found from the hints")
            return steps

        proof = follow(Graph(ops, lo, hi), hints, rest)
    if proof is None:
        raise ValueError("no proof found: the claim may hold by almost nothing, or the input "
                         "box may be too wide for the smooth functions and the products")
    cert: dict = {**head,
                  "nodes": [{k: _lit(v) for k, v in o.items()} for o in nodes],
                  "inputLow": _lit(lo), "inputHigh": _lit(hi)}
    if objective is not None:
        cert["objective"], cert["bound"] = _lit(cls[0][0]), _lit(cls[0][1])
    if claims:
        cert["claims"] = [{"objective": _lit(c), "bound": _lit(d)}
                          for c, d in cls[(objective is not None):]]
    if anys:
        cert["anyOf"] = []
        for cl, (a, c, d, strict) in zip(any_of, anys):
            o: dict = {}
            if "objective" in cl:
                o["objective"] = _lit(c)
            if "inputs" in cl:
                o["inputs"] = _lit(a)
            o["bound"] = _lit(d)
            if strict:
                o["strict"] = True
            cert["anyOf"].append(o)
    cert["proof"] = proof
    if name is not None:
        cert["name"] = name
    return cert


def net_graph_proof_certificate(*, nodes: Sequence[dict], input_low: Sequence,
                                input_high: Sequence, objective: Sequence | None = None,
                                bound=None, claims: Sequence | None = None,
                                any_of: Sequence | None = None, max_leaves: int = 4096,
                                hints: dict | None = None, name: str | None = None) -> dict:
    """A ``net-graph-proof`` certificate: every input in the box gives an output ``y`` of the
    network graph ``nodes`` (as in ``net_graph_bounds_certificate``) with ``objective · y ≤ bound``.

    ``claims``, a list of pairs ``(objective, bound)``, adds claims that must all hold. ``any_of``,
    a list of dictionaries ``{"objective": c, "inputs": a, "bound": d, "strict": False}``, replaces
    them: every input then meets at least one of ``a · x + c · y ≤ d``.

    The proof splits (leaky) ReLUs on the sign of their input and bounds each case by going back
    through the operations. Smooth functions, products of two nodes and softmaxes are bounded by
    lines and planes, and split too; with at most 8 inputs, the input box is halved instead. Needs
    numpy; scipy keeps large sparse layers small. Raises ``GraphCounterexample`` when the claim is
    false and an input that shows it is found, and ``ValueError`` when no proof is found within
    ``max_leaves`` leaves.

    ``hints``: the splits and the slopes that another verifier found, to start from; they are not
    trusted, and the search goes on where they are not enough. A tree of dictionaries:
    ``{"split": [k, j], "below": tree, "above": tree}`` for the sign of ReLU ``j`` of the ``k``-th
    layer of (leaky) ReLUs, ``{"split": ["input", j], "value": v, "below": tree, "above": tree}``
    for a cut of input ``j`` (such cuts come first), and leaves ``{"slopes": [[k, values], …]}``,
    with the slope between 0 and 1 of the line below each ReLU of layer ``k``, or ``None``; ``{}``
    is a leaf without any. ``verifier_hints`` makes this tree from a list of leaves."""
    return _prove({"kind": "net-graph-proof"}, nodes, input_low, input_high, objective, bound,
                  claims, any_of, max_leaves, name, [(lambda x: graph_eval(nodes, x), "")],
                  hints=hints)
