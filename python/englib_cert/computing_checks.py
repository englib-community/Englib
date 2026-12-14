"""Producers of computing certificates: parallel speed-up (``amdahl-speedup``), converter
resolution (``adc-resolution``) and quantum gate error budgets (``gate-budget``)."""

from __future__ import annotations

from fractions import Fraction

from ._common import _rat

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "amdahl_speedup_certificate",
    "adc_resolution_certificate",
    "gate_budget_certificate",
]


def _q(x) -> dict:
    return _rat(Fraction(str(x)) if isinstance(x, float) else Fraction(x))


def amdahl_speedup_certificate(*, parallel, processors, min_speedup) -> dict:
    """An ``amdahl-speedup`` certificate: a share, processors, a speed-up."""
    return {"kind": "amdahl-speedup", "parallel": _q(parallel), "processors": _q(processors),
            "minSpeedup": _q(min_speedup)}


def adc_resolution_certificate(*, full_scale, bits, max_step) -> dict:
    """An ``adc-resolution`` certificate: V, bits, V."""
    return {"kind": "adc-resolution", "fullScale": _q(full_scale), "bits": int(bits),
            "maxStep": _q(max_step)}


def gate_budget_certificate(*, gates, error_rate, min_success) -> dict:
    """A ``gate-budget`` certificate: gates, probabilities."""
    return {"kind": "gate-budget", "gates": int(gates), "errorRate": _q(error_rate),
            "minSuccess": _q(min_success)}
