"""Producers of nanotechnology certificates: confinement (``confinement-energy``), Coulomb blockade
(``coulomb-blockade``), Laplace pressure (``laplace-pressure``) and film thickness
(``film-thickness``)."""

from __future__ import annotations

from fractions import Fraction

from ._common import _rat

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "confinement_energy_certificate",
    "coulomb_blockade_certificate",
    "laplace_pressure_certificate",
    "film_thickness_certificate",
]


def _q(x) -> dict:
    return _rat(Fraction(str(x)) if isinstance(x, float) else Fraction(x))


def confinement_energy_certificate(*, planck, mass, width, level, max_energy) -> dict:
    """A ``confinement-energy`` certificate: J·s, kg, m, a level, J."""
    return {"kind": "confinement-energy", "planck": _q(planck), "mass": _q(mass),
            "width": _q(width), "level": int(level), "maxEnergy": _q(max_energy)}


def coulomb_blockade_certificate(*, charge, capacitance, boltzmann, temperature, ratio) -> dict:
    """A ``coulomb-blockade`` certificate: C, F, J/K, K, a ratio."""
    return {"kind": "coulomb-blockade", "charge": _q(charge), "capacitance": _q(capacitance),
            "boltzmann": _q(boltzmann), "temperature": _q(temperature), "ratio": _q(ratio)}


def laplace_pressure_certificate(*, tension, radius, max_pressure) -> dict:
    """A ``laplace-pressure`` certificate: N/m, m, Pa."""
    return {"kind": "laplace-pressure", "tension": _q(tension), "radius": _q(radius),
            "maxPressure": _q(max_pressure)}


def film_thickness_certificate(*, rate, time, low, high) -> dict:
    """A ``film-thickness`` certificate: nm/s, s, nm."""
    return {"kind": "film-thickness", "rate": _q(rate), "time": _q(time), "low": _q(low),
            "high": _q(high)}
