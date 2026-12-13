"""Producers of biomedical certificates: infusion dose (``infusion-dose``), indicator dilution
(``dye-dilution``) and ultrasound echo (``ultrasound-echo``). Models only, not medical advice."""

from __future__ import annotations

from fractions import Fraction

from ._common import _rat

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "infusion_dose_certificate",
    "dye_dilution_certificate",
    "ultrasound_echo_certificate",
]


def _q(x) -> dict:
    return _rat(Fraction(str(x)) if isinstance(x, float) else Fraction(x))


def infusion_dose_certificate(*, rate, concentration, weight, hours, min_dose,
                              max_dose) -> dict:
    """An ``infusion-dose`` certificate: mL/h, mg/mL, kg, h, mg/kg, mg/kg."""
    return {"kind": "infusion-dose", "rate": _q(rate), "concentration": _q(concentration),
            "weight": _q(weight), "hours": _q(hours), "minDose": _q(min_dose),
            "maxDose": _q(max_dose)}


def dye_dilution_certificate(*, dose, step, samples, min_flow, max_flow) -> dict:
    """A ``dye-dilution`` certificate: mg, s, samples in mg/L, L/s, L/s."""
    return {"kind": "dye-dilution", "dose": _q(dose), "step": _q(step),
            "samples": [_q(c) for c in samples], "minFlow": _q(min_flow),
            "maxFlow": _q(max_flow)}


def ultrasound_echo_certificate(*, impedance1, impedance2, max_echo) -> dict:
    """An ``ultrasound-echo`` certificate: two impedances (same unit), a fraction."""
    return {"kind": "ultrasound-echo", "impedance1": _q(impedance1),
            "impedance2": _q(impedance2), "maxEcho": _q(max_echo)}
