"""Producers of electrical certificates: plate capacitors (``plate-capacitor``), DC motors
(``dc-motor-speed``), sources and loads (``load-power``) and line losses (``line-loss``)."""

from __future__ import annotations

from fractions import Fraction

from ._common import _rat

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "plate_capacitor_certificate",
    "dc_motor_speed_certificate",
    "load_power_certificate",
    "line_loss_certificate",
]


def _q(x) -> dict:
    return _rat(Fraction(str(x)) if isinstance(x, float) else Fraction(x))


def plate_capacitor_certificate(*, permittivity, area, gap, min_capacitance) -> dict:
    """A ``plate-capacitor`` certificate: F/m, m², m, F."""
    return {"kind": "plate-capacitor", "permittivity": _q(permittivity), "area": _q(area),
            "gap": _q(gap), "minCapacitance": _q(min_capacitance)}


def dc_motor_speed_certificate(*, voltage, resistance, constant, torque, min_speed) -> dict:
    """A ``dc-motor-speed`` certificate: V, ohm, V·s/rad, N·m, rad/s."""
    return {"kind": "dc-motor-speed", "voltage": _q(voltage), "resistance": _q(resistance),
            "constant": _q(constant), "torque": _q(torque), "minSpeed": _q(min_speed)}


def load_power_certificate(*, voltage, source, load, min_power) -> dict:
    """A ``load-power`` certificate: V, ohm, ohm, W."""
    return {"kind": "load-power", "voltage": _q(voltage), "source": _q(source), "load": _q(load),
            "minPower": _q(min_power)}


def line_loss_certificate(*, resistance, active, reactive, voltage, max_loss) -> dict:
    """A ``line-loss`` certificate: ohm, W, var, V, W."""
    return {"kind": "line-loss", "resistance": _q(resistance), "active": _q(active),
            "reactive": _q(reactive), "voltage": _q(voltage), "maxLoss": _q(max_loss)}
