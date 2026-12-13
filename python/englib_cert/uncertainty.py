"""Producer of ``measurement-uncertainty`` certificates: the combined standard uncertainty of a
measurement result, from the standard uncertainties of its inputs (GUM, JCGM 100:2008)."""

from __future__ import annotations

import itertools
import math
from fractions import Fraction

from ._common import _rat
from .core import _tree, formula_value

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = ["measurement_uncertainty_certificate"]

#: Relative step of the central differences used to estimate slopes (floating point only).
_STEP = 1e-6
#: Points per input when sampling slopes over the ranges (estimate only; the checker decides).
_SAMPLES = 5


def _slope(f, x, i):
    """Central-difference slope of ``f`` in input ``i`` at ``x`` (floating point)."""
    h = _STEP * max(1.0, abs(x[i]))
    up, dn = list(x), list(x)
    up[i] += h
    dn[i] -= h
    return (formula_value(f, up) - formula_value(f, dn)) / (2 * h)


def _round_up(x: float, digits: int = 6) -> Fraction:
    """``x`` rounded up to ``digits`` significant digits, as a fraction."""
    if x <= 0:
        return Fraction(0)
    e = math.floor(math.log10(x)) - digits + 1
    return Fraction(math.ceil(x / 10 ** e)) * Fraction(10) ** e


def measurement_uncertainty_certificate(*, formula, inputs, uncertainty=None,
                                        independent=False) -> dict:
    """A ``measurement-uncertainty`` certificate.

    ``formula``: the measurement model (a ``Formula`` built with ``inp(i)``). ``inputs``: tuples
    ``(name, estimate, standard_uncertainty, lo, hi)``, where ``[lo, hi]`` is the range the
    input cannot leave. ``uncertainty``: the combined standard uncertainty claimed; when left
    out, the producer proposes one: with ``independent=True`` the GUM value ``√Σ cᵢ² uᵢ²``
    (exact only for a linear model), otherwise ``Σ Lᵢ uᵢ`` with ``Lᵢ`` the largest slope found
    by sampling the ranges, slightly raised. Nothing here is trusted: the checker proves the
    claim or says by how much it falls short."""
    est = [float(Fraction(e)) for _, e, _, _, _ in inputs]
    us = [float(Fraction(u)) for _, _, u, _, _ in inputs]
    if uncertainty is None:
        if independent:
            c = [_slope(formula, est, i) for i in range(len(inputs))]
            uncertainty = _round_up(math.sqrt(sum((ci * ui) ** 2 for ci, ui in zip(c, us))))
        else:
            grids = [[float(Fraction(lo)) + k * (float(Fraction(hi)) - float(Fraction(lo)))
                      / (_SAMPLES - 1) for k in range(_SAMPLES)] for _, _, _, lo, hi in inputs]
            L = [0.0] * len(inputs)
            for x in itertools.product(*grids):
                for i in range(len(inputs)):
                    L[i] = max(L[i], abs(_slope(formula, list(x), i)))
            uncertainty = _round_up(1.01 * sum(li * ui for li, ui in zip(L, us)))
    cert = {"kind": "measurement-uncertainty", "formula": _tree(formula),
            "inputs": [{"name": n, "estimate": _rat(Fraction(e)), "uncertainty": _rat(Fraction(u)),
                        "lo": _rat(Fraction(lo)), "hi": _rat(Fraction(hi))}
                       for n, e, u, lo, hi in inputs],
            "uncertainty": _rat(Fraction(uncertainty))}
    if independent:
        cert["independent"] = True
    return cert
