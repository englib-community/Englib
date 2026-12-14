"""Producers of electronics certificates: chip power (``switching-power``), solar cells
(``solar-efficiency``) and 4–20 mA loops (``loop-load``)."""

from __future__ import annotations

from fractions import Fraction

from ._common import _rat

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "switching_power_certificate",
    "solar_efficiency_certificate",
    "loop_load_certificate",
]


def _q(x) -> dict:
    return _rat(Fraction(str(x)) if isinstance(x, float) else Fraction(x))


def switching_power_certificate(*, activity, capacitance, voltage, frequency, max_power) -> dict:
    """A ``switching-power`` certificate: F, V, Hz, W."""
    return {"kind": "switching-power", "activity": _q(activity), "capacitance": _q(capacitance),
            "voltage": _q(voltage), "frequency": _q(frequency), "maxPower": _q(max_power)}


def solar_efficiency_certificate(*, max_power, open_voltage, short_current, irradiance, area,
                                 min_efficiency) -> dict:
    """A ``solar-efficiency`` certificate: W, V, A, W/m², m²."""
    return {"kind": "solar-efficiency", "maxPower": _q(max_power),
            "openVoltage": _q(open_voltage), "shortCurrent": _q(short_current),
            "irradiance": _q(irradiance), "area": _q(area), "minEfficiency": _q(min_efficiency)}


def loop_load_certificate(*, supply, min_voltage, full_current, loop) -> dict:
    """A ``loop-load`` certificate: V, V, mA, kΩ."""
    return {"kind": "loop-load", "supply": _q(supply), "minVoltage": _q(min_voltage),
            "fullCurrent": _q(full_current), "loop": _q(loop)}
