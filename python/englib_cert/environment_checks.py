"""Producers of environmental certificates: chimney plume (``plume-ground``), landfill life
(``landfill-life``) and energy payback (``energy-payback``)."""

from __future__ import annotations

from fractions import Fraction

from ._common import _rat

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "plume_ground_certificate",
    "landfill_life_certificate",
    "energy_payback_certificate",
]


def _q(x) -> dict:
    return _rat(Fraction(str(x)) if isinstance(x, float) else Fraction(x))


def plume_ground_certificate(*, emission, wind, spread_y, spread_z, height, limit) -> dict:
    """A ``plume-ground`` certificate: g/s, m/s, m, m, m, g/m³."""
    return {"kind": "plume-ground", "emission": _q(emission), "wind": _q(wind),
            "spreadY": _q(spread_y), "spreadZ": _q(spread_z), "height": _q(height),
            "limit": _q(limit)}


def landfill_life_certificate(*, volume, density, waste, recycled, min_years) -> dict:
    """A ``landfill-life`` certificate: m³, t/m³, t a year, a fraction, years."""
    return {"kind": "landfill-life", "volume": _q(volume), "density": _q(density),
            "waste": _q(waste), "recycled": _q(recycled), "minYears": _q(min_years)}


def energy_payback_certificate(*, embodied, yearly, life, max_payback, min_return) -> dict:
    """An ``energy-payback`` certificate: one energy unit, the same a year, years, years, no
    unit."""
    return {"kind": "energy-payback", "embodied": _q(embodied), "yearly": _q(yearly),
            "life": _q(life), "maxPayback": _q(max_payback), "minReturn": _q(min_return)}
