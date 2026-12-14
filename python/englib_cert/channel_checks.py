"""Producers of fluid certificates: atmospheric stability (``lapse-stability``), microchannels
(``microchannel-flow``), laminar pipe flow (``poiseuille-flow``) and upwind steps
(``upwind-courant``)."""

from __future__ import annotations

from fractions import Fraction

from ._common import _rat

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "lapse_stability_certificate",
    "microchannel_flow_certificate",
    "poiseuille_flow_certificate",
    "upwind_courant_certificate",
]


def _q(x) -> dict:
    return _rat(Fraction(str(x)) if isinstance(x, float) else Fraction(x))


def lapse_stability_certificate(*, lapse, gravity, heat_capacity) -> dict:
    """A ``lapse-stability`` certificate: K/m, m/s², J/(kg·K)."""
    return {"kind": "lapse-stability", "lapse": _q(lapse), "gravity": _q(gravity),
            "heatCapacity": _q(heat_capacity)}


def microchannel_flow_certificate(*, pressure, viscosity, length, radius, min_flow) -> dict:
    """A ``microchannel-flow`` certificate: Pa, Pa·s, m, m, m³/s."""
    return {"kind": "microchannel-flow", "pressure": _q(pressure), "viscosity": _q(viscosity),
            "length": _q(length), "radius": _q(radius), "minFlow": _q(min_flow)}


def poiseuille_flow_certificate(*, gradient, viscosity, radius, min_flow) -> dict:
    """A ``poiseuille-flow`` certificate: Pa/m, Pa·s, m, m³/s."""
    return {"kind": "poiseuille-flow", "gradient": _q(gradient), "viscosity": _q(viscosity),
            "radius": _q(radius), "minFlow": _q(min_flow)}


def upwind_courant_certificate(*, speed, time_step, cell_size) -> dict:
    """An ``upwind-courant`` certificate: m/s, s, m."""
    return {"kind": "upwind-courant", "speed": _q(speed), "timeStep": _q(time_step),
            "cellSize": _q(cell_size)}
