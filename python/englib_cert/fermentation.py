"""Producers of industrial biotechnology certificates: enzyme rate (``enzyme-rate``), fermenter
productivity (``fermenter-productivity``) and downstream recovery (``downstream-recovery``)."""

from __future__ import annotations

from fractions import Fraction

from ._common import _rat

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "enzyme_rate_certificate",
    "fermenter_productivity_certificate",
    "downstream_recovery_certificate",
]


def _q(x) -> dict:
    return _rat(Fraction(str(x)) if isinstance(x, float) else Fraction(x))


def enzyme_rate_certificate(*, vmax, km, substrate, min_rate) -> dict:
    """An ``enzyme-rate`` certificate (Michaelis-Menten)."""
    return {"kind": "enzyme-rate", "vmax": _q(vmax), "km": _q(km), "substrate": _q(substrate),
            "minRate": _q(min_rate)}


def fermenter_productivity_certificate(*, product, batch_time, turnaround,
                                       min_productivity) -> dict:
    """A ``fermenter-productivity`` certificate: product per batch, h, h, product per h."""
    return {"kind": "fermenter-productivity", "product": _q(product), "batchTime": _q(batch_time),
            "turnaround": _q(turnaround), "minProductivity": _q(min_productivity)}


def downstream_recovery_certificate(*, yields, min_overall) -> dict:
    """A ``downstream-recovery`` certificate: step yields and the overall claim, fractions."""
    return {"kind": "downstream-recovery", "yields": [_q(v) for v in yields],
            "minOverall": _q(min_overall)}
