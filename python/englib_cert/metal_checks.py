"""Producers of mineral processing certificates: electrowinning (``electrowinning-mass``), washing
(``wash-stages``) and dry slopes (``dry-slope``)."""

from __future__ import annotations

from fractions import Fraction

from ._common import _rat

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "electrowinning_mass_certificate",
    "wash_stages_certificate",
    "dry_slope_certificate",
]


def _q(x) -> dict:
    return _rat(Fraction(str(x)) if isinstance(x, float) else Fraction(x))


def electrowinning_mass_certificate(*, efficiency, current, time, molar_mass, charge, faraday,
                                    min_mass) -> dict:
    """An ``electrowinning-mass`` certificate: A, s, g/mol, C/mol, g."""
    return {"kind": "electrowinning-mass", "efficiency": _q(efficiency), "current": _q(current),
            "time": _q(time), "molarMass": _q(molar_mass), "charge": _q(charge),
            "faraday": _q(faraday), "minMass": _q(min_mass)}


def wash_stages_certificate(*, ratio, washes, max_left) -> dict:
    """A ``wash-stages`` certificate: a ratio, washes, a share."""
    return {"kind": "wash-stages", "ratio": _q(ratio), "washes": int(washes),
            "maxLeft": _q(max_left)}


def dry_slope_certificate(*, unit_weight, depth, friction, gradient) -> dict:
    """A ``dry-slope`` certificate: kN/m³, m, tan φ, tan β."""
    return {"kind": "dry-slope", "unitWeight": _q(unit_weight), "depth": _q(depth),
            "friction": _q(friction), "gradient": _q(gradient)}
