"""Producers of automotive certificates: rollover (``rollover-threshold``), crash pulses
(``crash-pulse``), regenerative braking (``regen-energy``) and charging (``charge-time``)."""

from __future__ import annotations

from fractions import Fraction

from ._common import _rat

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "rollover_threshold_certificate",
    "crash_pulse_certificate",
    "regen_energy_certificate",
    "charge_time_certificate",
]


def _q(x) -> dict:
    return _rat(Fraction(str(x)) if isinstance(x, float) else Fraction(x))


def rollover_threshold_certificate(*, gravity, track, height, min_threshold) -> dict:
    """A ``rollover-threshold`` certificate: m/s², m, m, m/s²."""
    return {"kind": "rollover-threshold", "gravity": _q(gravity), "track": _q(track),
            "height": _q(height), "minThreshold": _q(min_threshold)}


def crash_pulse_certificate(*, speed, crush, max_deceleration) -> dict:
    """A ``crash-pulse`` certificate: m/s, m, m/s²."""
    return {"kind": "crash-pulse", "speed": _q(speed), "crush": _q(crush),
            "maxDeceleration": _q(max_deceleration)}


def regen_energy_certificate(*, efficiency, mass, from_speed, to_speed, min_energy) -> dict:
    """A ``regen-energy`` certificate: an efficiency, kg, m/s, J."""
    return {"kind": "regen-energy", "efficiency": _q(efficiency), "mass": _q(mass),
            "fromSpeed": _q(from_speed), "toSpeed": _q(to_speed), "minEnergy": _q(min_energy)}


def charge_time_certificate(*, energy, power, efficiency, max_time) -> dict:
    """A ``charge-time`` certificate: kWh, kW, an efficiency, h."""
    return {"kind": "charge-time", "energy": _q(energy), "power": _q(power),
            "efficiency": _q(efficiency), "maxTime": _q(max_time)}
