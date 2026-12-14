"""Producers of biomedical certificates: repeated dosing (``dose-accumulation``), stress shielding
(``implant-share``), bone strain (``bone-strain``) and bioprinting (``bioprint-shear``)."""

from __future__ import annotations

from fractions import Fraction

from ._common import _rat

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "dose_accumulation_certificate",
    "implant_share_certificate",
    "bone_strain_certificate",
    "bioprint_shear_certificate",
]


def _q(x) -> dict:
    return _rat(Fraction(str(x)) if isinstance(x, float) else Fraction(x))


def dose_accumulation_certificate(*, rise, retained, max_peak) -> dict:
    """A ``dose-accumulation`` certificate: one concentration unit, a fraction."""
    return {"kind": "dose-accumulation", "rise": _q(rise), "retained": _q(retained),
            "maxPeak": _q(max_peak)}


def implant_share_certificate(*, implant_modulus, implant_area, bone_modulus, bone_area,
                              min_bone_share) -> dict:
    """An ``implant-share`` certificate: moduli and areas in one unit each, a share."""
    return {"kind": "implant-share", "implantModulus": _q(implant_modulus),
            "implantArea": _q(implant_area), "boneModulus": _q(bone_modulus),
            "boneArea": _q(bone_area), "minBoneShare": _q(min_bone_share)}


def bone_strain_certificate(*, stress, modulus, low, high) -> dict:
    """A ``bone-strain`` certificate: one stress unit, strains."""
    return {"kind": "bone-strain", "stress": _q(stress), "modulus": _q(modulus), "low": _q(low),
            "high": _q(high)}


def bioprint_shear_certificate(*, viscosity, flow, radius, max_shear) -> dict:
    """A ``bioprint-shear`` certificate: Pa·s, m³/s, m, Pa."""
    return {"kind": "bioprint-shear", "viscosity": _q(viscosity), "flow": _q(flow),
            "radius": _q(radius), "maxShear": _q(max_shear)}
