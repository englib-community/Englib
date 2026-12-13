"""Producers of materials certificates: brittle part survival (``weibull-survival``), creep of
plastics (``creep-strain``) and composite stiffness (``composite-modulus``)."""

from __future__ import annotations

from fractions import Fraction

from ._common import _rat

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "weibull_survival_certificate",
    "creep_strain_certificate",
    "composite_modulus_certificate",
]


def _q(x) -> dict:
    return _rat(Fraction(str(x)) if isinstance(x, float) else Fraction(x))


def weibull_survival_certificate(*, reference_volume, reference_stress, weibull_modulus,
                                 volume, stress, min_survival) -> dict:
    """A ``weibull-survival`` certificate: a brittle part of ``volume`` under ``stress`` holds
    with a chance of at least ``min_survival``, with the material's ``reference_volume``,
    ``reference_stress`` and whole ``weibull_modulus`` from tests."""
    return {"kind": "weibull-survival", "referenceVolume": _q(reference_volume),
            "referenceStress": _q(reference_stress), "weibullModulus": int(weibull_modulus),
            "volume": _q(volume), "stress": _q(stress), "minSurvival": _q(min_survival)}


def creep_strain_certificate(*, stress, modulus, time_constant, time, max_strain) -> dict:
    """A ``creep-strain`` certificate (Kelvin–Voigt): under a constant ``stress``, a part with
    ``modulus`` and ``time_constant`` creeps at most to ``max_strain`` until ``time``."""
    return {"kind": "creep-strain", "stress": _q(stress), "modulus": _q(modulus),
            "timeConstant": _q(time_constant), "time": _q(time), "maxStrain": _q(max_strain)}


def composite_modulus_certificate(*, phases, min_modulus, max_modulus=None) -> dict:
    """A ``composite-modulus`` certificate: ``phases`` is a list of ``(fraction, modulus)``;
    the Reuss estimate is at least ``min_modulus`` and, when given, the Voigt estimate at most
    ``max_modulus``."""
    cert = {"kind": "composite-modulus",
            "phases": [{"fraction": _q(f), "modulus": _q(e)} for f, e in phases],
            "minModulus": _q(min_modulus)}
    if max_modulus is not None:
        cert["maxModulus"] = _q(max_modulus)
    return cert
