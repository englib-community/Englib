"""Producers of environmental biotechnology certificates: screening (``screening-hits``),
chemostats (``chemostat-biomass``), biological control (``pest-balance``) and nanoparticle
diffusion (``particle-diffusion``)."""

from __future__ import annotations

from fractions import Fraction

from ._common import _rat

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "screening_hits_certificate",
    "chemostat_biomass_certificate",
    "pest_balance_certificate",
    "particle_diffusion_certificate",
]


def _q(x) -> dict:
    return _rat(Fraction(str(x)) if isinstance(x, float) else Fraction(x))


def screening_hits_certificate(*, probability, samples, min_chance) -> dict:
    """A ``screening-hits`` certificate: probabilities, a number of samples."""
    return {"kind": "screening-hits", "probability": _q(probability), "samples": int(samples),
            "minChance": _q(min_chance)}


def chemostat_biomass_certificate(*, mu_max, half_saturation, yield_, dilution, feed,
                                  min_biomass) -> dict:
    """A ``chemostat-biomass`` certificate: 1/h, concentrations in one unit."""
    return {"kind": "chemostat-biomass", "muMax": _q(mu_max),
            "halfSaturation": _q(half_saturation), "yield": _q(yield_), "dilution": _q(dilution),
            "feed": _q(feed), "minBiomass": _q(min_biomass)}


def pest_balance_certificate(*, growth, attack, conversion, death, max_pest) -> dict:
    """A ``pest-balance`` certificate: rates per time, pests per area."""
    return {"kind": "pest-balance", "growth": _q(growth), "attack": _q(attack),
            "conversion": _q(conversion), "death": _q(death), "maxPest": _q(max_pest)}


def particle_diffusion_certificate(*, boltzmann, temperature, viscosity, radius,
                                   min_diffusivity) -> dict:
    """A ``particle-diffusion`` certificate: SI units."""
    return {"kind": "particle-diffusion", "boltzmann": _q(boltzmann),
            "temperature": _q(temperature), "viscosity": _q(viscosity), "radius": _q(radius),
            "minDiffusivity": _q(min_diffusivity)}
