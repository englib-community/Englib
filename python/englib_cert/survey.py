"""Producers of survey certificates: levelling loop (``levelling-loop``), Helmert
transformation (``helmert-fit``) and ground sample distance (``ground-sample``)."""

from __future__ import annotations

from fractions import Fraction

from ._common import _rat

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "levelling_loop_certificate",
    "helmert_fit_certificate",
    "ground_sample_certificate",
]


def _q(x) -> dict:
    return _rat(Fraction(str(x)) if isinstance(x, float) else Fraction(x))


def levelling_loop_certificate(*, steps, lengths, coefficient) -> dict:
    """A ``levelling-loop`` certificate: steps in m, lengths in km, coefficient in m per
    sqrt(km) (from the specification of the survey)."""
    return {"kind": "levelling-loop", "steps": [_q(d) for d in steps],
            "lengths": [_q(x) for x in lengths], "coefficient": _q(coefficient)}


def helmert_fit_certificate(*, p, q, tx, ty, source, target, tolerance) -> dict:
    """A ``helmert-fit`` certificate: ``source`` and ``target`` are lists of ``(x, y)`` in m."""
    return {"kind": "helmert-fit", "p": _q(p), "q": _q(q), "tx": _q(tx), "ty": _q(ty),
            "sourceX": [_q(x) for x, _ in source], "sourceY": [_q(y) for _, y in source],
            "targetX": [_q(x) for x, _ in target], "targetY": [_q(y) for _, y in target],
            "tolerance": _q(tolerance)}


def ground_sample_certificate(*, height, pixel, focal_length, max_gsd) -> dict:
    """A ``ground-sample`` certificate: every value in m."""
    return {"kind": "ground-sample", "height": _q(height), "pixel": _q(pixel),
            "focalLength": _q(focal_length), "maxGsd": _q(max_gsd)}
