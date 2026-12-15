"""Producers of neural network certificates: output bounds of a feed-forward ReLU network over a
box of inputs (``relu-bounds``).

Weights given as floats are taken **exactly** (``Fraction(0.1)`` is the binary value the network
uses, not 1/10): the certificate is about the network as stored. A network from PyTorch::

    layers = [(m.weight.tolist(), m.bias.tolist()) for m in model if isinstance(m, nn.Linear)]

(ReLU between the linear layers, none after the last; normalisation of inputs and outputs must be
folded into the first and last layers). Floating-point inference rounds: leave a margin.
"""

from __future__ import annotations

import itertools
from fractions import Fraction
from typing import Sequence

from ._common import _rat

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "relu_bounds",
    "relu_bounds_certificate",
    "relu_eval",
]

Layers = Sequence[tuple[Sequence[Sequence], Sequence]]


def _exact(x) -> Fraction:
    return Fraction(x)


def _layers(layers: Layers) -> list[tuple[list[list[Fraction]], list[Fraction]]]:
    return [([[_exact(w) for w in row] for row in W], [_exact(b) for b in bias])
            for W, bias in layers]


def relu_eval(layers: Layers, x: Sequence) -> list[Fraction]:
    """The output of the network for the input ``x``, in exact arithmetic."""
    v = [_exact(a) for a in x]
    net = _layers(layers)
    for i, (W, b) in enumerate(net):
        v = [sum((w * a for w, a in zip(row, v)), Fraction(0)) + bi for row, bi in zip(W, b)]
        if i < len(net) - 1:
            v = [max(Fraction(0), a) for a in v]
    return v


def _ibp(net, lo: list[Fraction], hi: list[Fraction]) -> tuple[list[Fraction], list[Fraction]]:
    for i, (W, b) in enumerate(net):
        nlo, nhi = [], []
        for row, bi in zip(W, b):
            nlo.append(sum((w * (l if w >= 0 else u) for w, l, u in zip(row, lo, hi)),
                           Fraction(0)) + bi)
            nhi.append(sum((w * (u if w >= 0 else l) for w, l, u in zip(row, lo, hi)),
                           Fraction(0)) + bi)
        lo, hi = nlo, nhi
        if i < len(net) - 1:
            lo = [max(Fraction(0), a) for a in lo]
            hi = [max(Fraction(0), a) for a in hi]
    return lo, hi


def _cells(lo: list[Fraction], hi: list[Fraction], splits: Sequence[int]):
    parts = [[(l + (u - l) * i / k, l + (u - l) * (i + 1) / k) for i in range(k)]
             for l, u, k in zip(lo, hi, splits)]
    for cell in itertools.product(*parts):
        yield [p[0] for p in cell], [p[1] for p in cell]


def relu_bounds(layers: Layers, input_low: Sequence, input_high: Sequence,
                splits: Sequence[int] | None = None) -> tuple[list[Fraction], list[Fraction]]:
    """The bounds the ``relu-bounds`` checker computes: interval propagation on each cell of the
    split input box, the least lower and greatest upper bound over the cells."""
    net = _layers(layers)
    lo = [_exact(a) for a in input_low]
    hi = [_exact(a) for a in input_high]
    ks = list(splits) if splits is not None else [1] * len(lo)
    out_lo: list[Fraction] | None = None
    out_hi: list[Fraction] = []
    for cl, cu in _cells(lo, hi, ks):
        a, b = _ibp(net, cl, cu)
        if out_lo is None:
            out_lo, out_hi = a, b
        else:
            out_lo = [min(p, q) for p, q in zip(out_lo, a)]
            out_hi = [max(p, q) for p, q in zip(out_hi, b)]
    assert out_lo is not None
    return out_lo, out_hi


def relu_bounds_certificate(*, layers: Layers, input_low: Sequence, input_high: Sequence,
                            output_low: Sequence | None = None,
                            output_high: Sequence | None = None,
                            splits: Sequence[int] | None = None,
                            training: Sequence[Sequence] | None = None,
                            name: str | None = None) -> dict:
    """A ``relu-bounds`` certificate. Without claimed bounds, those computed by ``relu_bounds``
    are claimed (add a margin for floating-point inference yourself)."""
    if output_low is None or output_high is None:
        a, b = relu_bounds(layers, input_low, input_high, splits)
        output_low = a if output_low is None else output_low
        output_high = b if output_high is None else output_high
    cert: dict = {"kind": "relu-bounds",
                  "layers": [{"weights": [[_rat(_exact(w)) for w in row] for row in W],
                              "bias": [_rat(_exact(b)) for b in bias]} for W, bias in layers],
                  "inputLow": [_rat(_exact(a)) for a in input_low],
                  "inputHigh": [_rat(_exact(a)) for a in input_high]}
    if splits is not None:
        cert["splits"] = [int(k) for k in splits]
    cert["outputLow"] = [_rat(_exact(a)) for a in output_low]
    cert["outputHigh"] = [_rat(_exact(a)) for a in output_high]
    if training is not None:
        cert["training"] = [[_rat(_exact(a)) for a in t] for t in training]
    if name is not None:
        cert["name"] = name
    return cert
