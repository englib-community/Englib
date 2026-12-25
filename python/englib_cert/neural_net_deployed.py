"""Producer of ``relu-deployed`` certificates: linear claims on the outputs of a ReLU network **as
it runs**, in floating point or in integers, for every input of a box.

It joins two producers. The gaps between the outputs as deployed and those in exact arithmetic are
those of ``relu_float_gap`` or ``quantized_net_gap``. Each bound is then lowered by
``sum |objective_k| gap_k``, and ``relu_proof_certificate`` searches for a proof of these
stricter claims on the exact network.
"""

from __future__ import annotations

from fractions import Fraction
from typing import Mapping, Sequence

from ._common import _rat
from .neural_net import Layers, ReluCounterexample, _exact, relu_eval, relu_proof_certificate
from .neural_net_float_gap import relu_float_gap
from .neural_net_quant_gap import quantized_net_gap, quantized_net_gap_certificate

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = ["DeployedMarginError", "relu_deployed_certificate"]

_INTEGERS = ("layers", "output_scales", "input_scale", "input_min", "input_max", "rounding")


class DeployedMarginError(ValueError):
    """The claims may hold on the exact network, but not by enough: at ``input``, a claim holds by
    less than the gap to the deployed network. Nothing is said of the deployed network."""

    def __init__(self, x, gap):
        super().__init__("the claims leave less room than the gaps between the deployed and the "
                         f"exact network ({[float(g) for g in gap]}), at the input "
                         f"{[float(a) for a in x]}: use finer splits, a more precise arithmetic "
                         "or a weaker claim")
        self.input, self.gap = x, gap


def _dot(c, y):
    return sum((_exact(a) * b for a, b in zip(c, y)), Fraction(0))


def relu_deployed_certificate(*, layers: Layers, input_low: Sequence, input_high: Sequence,
                              objective: Sequence | None = None, bound=None,
                              claims: Sequence | None = None, any_of: Sequence | None = None,
                              input_constraints: Sequence | None = None,
                              splits: Sequence[int] | None = None, fmt: str | None = None,
                              products: str | None = None, output: str | None = None,
                              subnormals: str = "keep", integers: Mapping | None = None,
                              max_leaves: int = 4096, lemmas: str = "none",
                              search: str = "auto",
                              name: str | None = None) -> dict:
    """A ``relu-deployed`` certificate: the claims hold for the outputs of the network as it runs.

    The network, the input set and the claims (``objective`` and ``bound``, ``claims``, ``any_of``)
    are given as to ``relu_proof_certificate``. Give either ``fmt``, a floating-point format, with
    ``products``, ``output`` and ``subnormals`` as in ``relu_float_gap``; or ``integers``, a
    dictionary with ``layers`` (of ``quantize_layer``), ``output_scales``, ``input_scale``,
    ``input_min``, ``input_max``, ``rounding`` and optionally ``input_zero`` and
    ``accumulator_bits``, as in ``quantized_net_gap``: the claims are then about the dequantised
    outputs. ``splits`` cuts the box for the gaps only. ``max_leaves``, ``lemmas`` and ``search``
    are those of ``relu_proof_certificate``.

    Raises ``ReluCounterexample`` when the claims are false for the network in exact arithmetic,
    ``DeployedMarginError`` when they hold there at the input found but by less than the gap, and
    ``ValueError`` when no proof is found."""
    if (fmt is None) == (integers is None):
        raise ValueError("give either fmt (floating point) or integers")
    box = (input_low, input_high)
    if integers is None:
        gap = relu_float_gap(layers, *box, splits, fmt, products, output, subnormals)
        how = {"format": fmt}
        how.update({k: v for k, v in (("products", products), ("output", output)) if v is not None})
        if subnormals != "keep":
            how["subnormals"] = subnormals
        deployed = {"float": how}
    else:
        missing = [k for k in _INTEGERS if k not in integers]
        extra = set(integers) - set(_INTEGERS) - {"input_zero", "accumulator_bits"}
        if missing or extra or products or output or subnormals != "keep":
            raise ValueError(f"integers: give {', '.join(_INTEGERS)}, and optionally input_zero "
                             "and accumulator_bits; products, output and subnormals go with fmt")
        q = {k: v for k, v in integers.items() if v is not None}
        gap = quantized_net_gap(reference=layers, input_low=box[0], input_high=box[1],
                                splits=splits, **q)
        whole = quantized_net_gap_certificate(reference=layers, input_low=box[0],
                                              input_high=box[1], splits=splits, gap=gap, **q)
        deployed = {"integers": {k: v for k, v in whole.items()
                                 if k not in ("kind", "reference", "inputLow", "inputHigh",
                                              "splits", "gap")}}

    def less(c, d):
        return _exact(d) - sum((abs(_exact(a)) * g for a, g in zip(c, gap)), Fraction(0))

    strict_claims = None if claims is None else [(c, less(c, d)) for c, d in claims]
    strict_any = None if any_of is None else [
        dict(cl, bound=less(cl.get("objective", []), cl["bound"])) for cl in any_of]
    try:
        proof = relu_proof_certificate(
            layers=layers, input_low=input_low, input_high=input_high, objective=objective,
            bound=None if bound is None else less(objective or [], bound), claims=strict_claims,
            any_of=strict_any, input_constraints=input_constraints, lemmas=lemmas,
            max_leaves=max_leaves, name=name, search=search)
    except ReluCounterexample as e:
        y = relu_eval(layers, e.input)
        if any_of is not None:
            def meets(cl):
                v = _dot(cl.get("objective", []), y) + _dot(cl.get("inputs", []), e.input)
                return v < _exact(cl["bound"]) if cl.get("strict") else v <= _exact(cl["bound"])
            true = any(meets(cl) for cl in any_of)
        else:
            both = ([] if objective is None else [(objective, bound)]) + list(claims or [])
            true = all(_dot(c, y) <= _exact(d) for c, d in both)
        if true:
            raise DeployedMarginError(e.input, gap) from None
        raise
    cert = {"kind": "relu-deployed"}
    for k, v in proof.items():
        if k == "kind":
            continue
        cert[k] = v
        if k == "inputHigh" and splits is not None:
            cert["splits"] = list(splits)
    # the claims as they are made, on the deployed network
    if bound is not None:
        cert["bound"] = _rat(_exact(bound))
    for o, (_, d) in zip(cert.get("claims", []), claims or []):
        o["bound"] = _rat(_exact(d))
    for o, cl in zip(cert.get("anyOf", []), any_of or []):
        o["bound"] = _rat(_exact(cl["bound"]))
    nodes = cert.pop("nodes")
    cert.update(deployed)
    cert["gap"] = [_rat(g) for g in gap]
    cert["nodes"] = nodes
    return cert
