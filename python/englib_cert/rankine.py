"""Producer of ``rankine-cycle`` certificates: a steam cycle gives at least a net power and an
efficiency, with IAPWS-IF97, and obeys the second law."""

from __future__ import annotations

from fractions import Fraction

from ._common import _rat

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = ["rankine_cycle_certificate"]


def rankine_cycle_certificate(*, pressure, steam_temperature, condenser_temperature, dryness,
                              feed_temperature, flow, min_power, min_efficiency) -> dict:
    """A ``rankine-cycle`` certificate. Units: MPa, K, kg/s, kW; ``min_efficiency`` is a
    fraction. Numbers as fractions, integers or decimal strings. The checker proves the claim
    with IAPWS-IF97, or names the step that fails and what can be proved."""
    q = lambda x: _rat(Fraction(x))
    return {"kind": "rankine-cycle", "pressure": q(pressure),
            "steamTemperature": q(steam_temperature),
            "condenserTemperature": q(condenser_temperature), "dryness": q(dryness),
            "feedTemperature": q(feed_temperature), "flow": q(flow), "minPower": q(min_power),
            "minEfficiency": q(min_efficiency)}
