"""Producers of biomedical certificates: nerve stimulus (``stimulus-current``), muscle force
(``muscle-force``), cardiac output (``cardiac-output``) and heart rate range
(``heart-rate-range``). Models only, not medical advice."""

from __future__ import annotations

from fractions import Fraction

from ._common import _rat

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "stimulus_current_certificate",
    "muscle_force_certificate",
    "cardiac_output_certificate",
    "heart_rate_range_certificate",
]


def _q(x) -> dict:
    return _rat(Fraction(str(x)) if isinstance(x, float) else Fraction(x))


def stimulus_current_certificate(*, rheobase, chronaxie, width, max_current) -> dict:
    """A ``stimulus-current`` certificate: mA, ms, ms, mA."""
    return {"kind": "stimulus-current", "rheobase": _q(rheobase), "chronaxie": _q(chronaxie),
            "width": _q(width), "maxCurrent": _q(max_current)}


def muscle_force_certificate(*, weight, muscle_arm, load_arm, max_muscle) -> dict:
    """A ``muscle-force`` certificate: N, lengths in one unit, N."""
    return {"kind": "muscle-force", "weight": _q(weight), "muscleArm": _q(muscle_arm),
            "loadArm": _q(load_arm), "maxMuscle": _q(max_muscle)}


def cardiac_output_certificate(*, oxygen_use, arterial, venous, min_flow) -> dict:
    """A ``cardiac-output`` certificate: mL/min, mL/L, mL/L, L/min."""
    return {"kind": "cardiac-output", "oxygenUse": _q(oxygen_use), "arterial": _q(arterial),
            "venous": _q(venous), "minFlow": _q(min_flow)}


def heart_rate_range_certificate(*, intervals, min_rate, max_rate) -> dict:
    """A ``heart-rate-range`` certificate: intervals in s, rates per minute."""
    return {"kind": "heart-rate-range", "intervals": [_q(v) for v in intervals],
            "minRate": _q(min_rate), "maxRate": _q(max_rate)}
