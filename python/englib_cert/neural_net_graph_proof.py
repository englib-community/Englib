"""Producer of ``net-graph-proof`` certificates: linear claims on the outputs of a network graph
(convolutions, batch normalisations, residual connections, pooling, activations), for every input of
a box, with a proof by case splits and backward linear bounds that the checker computes again.
"""

from __future__ import annotations

from fractions import Fraction
from typing import Sequence

from .neural_net import _exact, _expand, _lit, graph_eval

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = ["GraphCounterexample", "net_graph_proof_certificate"]


class GraphCounterexample(ValueError):
    """What ``net_graph_proof_certificate`` was asked to prove is false: the input ``input`` (exact
    fractions, in the box) gives an output that breaks it. The output is computed exactly, except
    the sigmoid, tanh and softmax, which are computed in floating point."""

    def __init__(self, x: Sequence[Fraction], message: str):
        self.input = list(x)
        super().__init__(message)


def _dot(c, v):
    return sum((a * b for a, b in zip(c, v)), Fraction(0))


def _prove(head, nodes, input_low, input_high, objective, bound, claims, any_of, max_leaves, name,
           runs, boxes=None):
    """A certificate that starts with ``head``. ``runs``: pairs of a function that evaluates the
    network and of what to say of it, to test inputs that look like counterexamples. ``boxes`` of the
    expanded operations and the input box: the ``run`` of ``_graph_backward.search``."""
    from ._graph_backward import search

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

    proof = search(ops, lo, hi, cls, anys, max_leaves, test, boxes and boxes(ops, lo, hi))
    if proof is None:
        raise ValueError("no proof found: the claim may hold by almost nothing, or a softmax "
                         "may need a smaller box")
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
                                name: str | None = None) -> dict:
    """A ``net-graph-proof`` certificate: every input in the box gives an output ``y`` of the
    network graph ``nodes`` (as in ``net_graph_bounds_certificate``) with ``objective · y ≤ bound``.

    ``claims``, a list of pairs ``(objective, bound)``, adds claims that must all hold. ``any_of``,
    a list of dictionaries ``{"objective": c, "inputs": a, "bound": d, "strict": False}``, replaces
    them: every input then meets at least one of ``a · x + c · y ≤ d``.

    The proof splits (leaky) ReLUs on the sign of their input and bounds each case by going back
    through the operations. The sigmoid and tanh are bounded by lines, and split too; the softmax by its
    range only, so a claim that needs more than that gets no proof. Needs numpy; scipy keeps large sparse layers small. Raises
    ``GraphCounterexample`` when the claim is false and an input that shows it is found, and
    ``ValueError`` when no proof is found within ``max_leaves`` leaves."""
    return _prove({"kind": "net-graph-proof"}, nodes, input_low, input_high, objective, bound,
                  claims, any_of, max_leaves, name, [(lambda x: graph_eval(nodes, x), "")])
