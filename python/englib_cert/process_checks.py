"""Producers of chemical process certificates: step response (``step-response``), combustion air
(``combustion-air``), carbon capture intensity (``capture-intensity``) and treatment trains
(``treatment-train``)."""

from __future__ import annotations

from fractions import Fraction

from ._common import _rat

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "step_response_certificate",
    "combustion_air_certificate",
    "capture_intensity_certificate",
    "treatment_train_certificate",
]


def _q(x) -> dict:
    return _rat(Fraction(str(x)) if isinstance(x, float) else Fraction(x))


def step_response_certificate(*, gain, step, time_constant, time, share) -> dict:
    """A ``step-response`` certificate: times in one unit, the share a fraction."""
    return {"kind": "step-response", "gain": _q(gain), "step": _q(step),
            "timeConstant": _q(time_constant), "time": _q(time), "share": _q(share)}


def combustion_air_certificate(*, carbon, hydrogen, oxygen_atoms, supplied, min_ratio) -> dict:
    """A ``combustion-air`` certificate: atoms per molecule, mol O₂ per mol fuel, a ratio."""
    return {"kind": "combustion-air", "carbon": _q(carbon), "hydrogen": _q(hydrogen),
            "oxygenAtoms": _q(oxygen_atoms), "supplied": _q(supplied), "minRatio": _q(min_ratio)}


def capture_intensity_certificate(*, intensity, captured, penalty, max_intensity) -> dict:
    """A ``capture-intensity`` certificate: t/MWh, fractions, t/MWh."""
    return {"kind": "capture-intensity", "intensity": _q(intensity), "captured": _q(captured),
            "penalty": _q(penalty), "maxIntensity": _q(max_intensity)}


def treatment_train_certificate(*, removals, min_removal) -> dict:
    """A ``treatment-train`` certificate: stage removals and the overall claim, fractions."""
    return {"kind": "treatment-train", "removals": [_q(v) for v in removals],
            "minRemoval": _q(min_removal)}
