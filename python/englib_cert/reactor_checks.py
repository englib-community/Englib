"""Producers of chemical process certificates: cooled reactors (``reactor-temperature``),
activated sludge (``sludge-age``), battery packs (``battery-pack``) and mixing (``stream-mix``)."""

from __future__ import annotations

from fractions import Fraction

from ._common import _rat

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "reactor_temperature_certificate",
    "sludge_age_certificate",
    "battery_pack_certificate",
    "stream_mix_certificate",
]


def _q(x) -> dict:
    return _rat(Fraction(str(x)) if isinstance(x, float) else Fraction(x))


def reactor_temperature_certificate(*, feed_temperature, coolant_temperature, adiabatic_rise,
                                    cooling, conversion, max_temperature) -> dict:
    """A ``reactor-temperature`` certificate: K, a cooling number, a conversion."""
    return {"kind": "reactor-temperature", "feedTemperature": _q(feed_temperature),
            "coolantTemperature": _q(coolant_temperature), "adiabaticRise": _q(adiabatic_rise),
            "cooling": _q(cooling), "conversion": _q(conversion),
            "maxTemperature": _q(max_temperature)}


def sludge_age_certificate(*, volume, solids, waste_flow, waste_solids, flow, pollution, min_age,
                           max_ratio) -> dict:
    """A ``sludge-age`` certificate: m³, kg/m³, m³/day, days, 1/day."""
    return {"kind": "sludge-age", "volume": _q(volume), "solids": _q(solids),
            "wasteFlow": _q(waste_flow), "wasteSolids": _q(waste_solids), "flow": _q(flow),
            "pollution": _q(pollution), "minAge": _q(min_age), "maxRatio": _q(max_ratio)}


def battery_pack_certificate(*, series, parallel, cell_voltage, cell_capacity, current, min_energy,
                             min_hours) -> dict:
    """A ``battery-pack`` certificate: cells, V, Ah, A, Wh, h."""
    return {"kind": "battery-pack", "series": int(series), "parallel": int(parallel),
            "cellVoltage": _q(cell_voltage), "cellCapacity": _q(cell_capacity),
            "current": _q(current), "minEnergy": _q(min_energy), "minHours": _q(min_hours)}


def stream_mix_certificate(*, flow1, concentration1, flow2, concentration2,
                           max_concentration) -> dict:
    """A ``stream-mix`` certificate: flows and concentrations in one unit each."""
    return {"kind": "stream-mix", "flow1": _q(flow1), "concentration1": _q(concentration1),
            "flow2": _q(flow2), "concentration2": _q(concentration2),
            "maxConcentration": _q(max_concentration)}
