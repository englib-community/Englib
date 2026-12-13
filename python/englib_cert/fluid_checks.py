"""Producers of fluid and heat certificates: vortex shedding (``vortex-shedding``), pipe
insulation (``pipe-insulation``) and flowmeters (``venturi-flow``)."""

from __future__ import annotations

from fractions import Fraction

from ._common import _rat

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "vortex_shedding_certificate",
    "pipe_insulation_certificate",
    "venturi_flow_certificate",
]


def _q(x) -> dict:
    return _rat(Fraction(str(x)) if isinstance(x, float) else Fraction(x))


def vortex_shedding_certificate(*, strouhal, diameter, natural_frequency, max_wind_speed,
                                margin) -> dict:
    """A ``vortex-shedding`` certificate: wind up to ``max_wind_speed`` (m/s) sheds vortices
    from a cylinder of ``diameter`` (m) at most at ``natural_frequency / margin`` (Hz)."""
    return {"kind": "vortex-shedding", "strouhal": _q(strouhal), "diameter": _q(diameter),
            "naturalFrequency": _q(natural_frequency), "maxWindSpeed": _q(max_wind_speed),
            "margin": _q(margin)}


def pipe_insulation_certificate(*, conductivity, outside_coefficient, pipe_radius,
                                outer_radius, temperature_difference, max_loss) -> dict:
    """A ``pipe-insulation`` certificate: W/(m·K), W/(m²·K), m, m, K, W/m."""
    return {"kind": "pipe-insulation", "conductivity": _q(conductivity),
            "outsideCoefficient": _q(outside_coefficient), "pipeRadius": _q(pipe_radius),
            "outerRadius": _q(outer_radius),
            "temperatureDifference": _q(temperature_difference), "maxLoss": _q(max_loss)}


def venturi_flow_certificate(*, discharge_coefficient, throat_area, beta, density,
                             pressure_difference, min_flow, max_flow) -> dict:
    """A ``venturi-flow`` certificate: no unit, m², no unit, kg/m³, Pa, m³/s, m³/s."""
    return {"kind": "venturi-flow", "dischargeCoefficient": _q(discharge_coefficient),
            "throatArea": _q(throat_area), "beta": _q(beta), "density": _q(density),
            "pressureDifference": _q(pressure_difference), "minFlow": _q(min_flow),
            "maxFlow": _q(max_flow)}
