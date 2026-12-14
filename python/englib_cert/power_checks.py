"""Producers of electrical power certificates: transformer efficiency (``transformer-efficiency``)
and small hydro plants (``hydro-power``)."""

from __future__ import annotations

from fractions import Fraction

from ._common import _rat

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "transformer_efficiency_certificate",
    "hydro_power_certificate",
]


def _q(x) -> dict:
    return _rat(Fraction(str(x)) if isinstance(x, float) else Fraction(x))


def transformer_efficiency_certificate(*, rated, iron_loss, copper_loss, load,
                                       min_efficiency) -> dict:
    """A ``transformer-efficiency`` certificate: kW, a load share, an efficiency."""
    return {"kind": "transformer-efficiency", "rated": _q(rated), "ironLoss": _q(iron_loss),
            "copperLoss": _q(copper_loss), "load": _q(load), "minEfficiency": _q(min_efficiency)}


def hydro_power_certificate(*, efficiency, density, gravity, flow, gross_head, loss_coefficient,
                            min_power) -> dict:
    """A ``hydro-power`` certificate: kg/m³, m/s², m³/s, m, s²/m⁵, W."""
    return {"kind": "hydro-power", "efficiency": _q(efficiency), "density": _q(density),
            "gravity": _q(gravity), "flow": _q(flow), "grossHead": _q(gross_head),
            "lossCoefficient": _q(loss_coefficient), "minPower": _q(min_power)}
