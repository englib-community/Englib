"""Producer of ``prediction`` certificates: one number of a simulation with all its errors."""

from __future__ import annotations

import math
from fractions import Fraction

from ._common import _rat, read_fraction
from .few_tests import few_tests_certificate

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "prediction_certificate",
    "prediction_model",
]


def _q(v) -> Fraction:
    """A number as an exact fraction: a decimal number means what it says."""
    if isinstance(v, dict):
        return read_fraction(v)
    return Fraction(str(v)) if isinstance(v, float) else Fraction(v)


def prediction_model(numerical, inputs, box, *, scale=1) -> tuple[Fraction, Fraction]:
    """The range of the exact model when each input is in its range of ``box`` (pairs, in the order
    of ``inputs``), from the ``goal`` of the ``tri-error`` certificate ``numerical``."""
    s = _q(scale)
    ends = sorted(s * _q(numerical["goal"][k]) for k in ("lo", "hi"))
    low = high = Fraction(1)
    for i, (a, b) in zip(inputs, box, strict=True):
        a, b, r = _q(a), _q(b), _q(i["reference"])
        if i["role"] == "load":
            low, high = low * a / r, high * b / r
        elif i["role"] == "coefficient":
            low, high = low * r / b, high * r / a
        else:
            raise ValueError(f"role: 'load' or 'coefficient', not {i['role']!r}")
    return min(ends[0] * low, ends[0] * high), max(ends[1] * low, ends[1] * high)


def prediction_certificate(numerical, inputs, tests, *, max_error, low=None, high=None, scale=1,
                           quantity=None, units=None, digits=6) -> dict:
    """A ``prediction`` certificate: the real quantity is at least ``low`` and at most ``high`` for
    all inputs in their ranges.

    ``numerical``: a ``tri-error`` certificate with a ``goal`` (``tri_goal``), for ``c = 0``
    and ``g = 0``.
    ``inputs``: dictionaries with ``name``, ``units``, ``role`` (``"load"`` or ``"coefficient"``),
    ``reference`` (its value in ``numerical``), ``low`` and ``high`` (its range in use),
    ``minSlope`` and ``maxSlope`` (how fast the *error of the model* may change with it: an
    assumption).
    ``tests``: dictionaries with ``at``, ``measured``, ``uncertainty`` and, if the inputs of the
    test are uncertain, ``from`` and ``to``. The values predicted for the tests are computed here
    from ``numerical``.
    ``max_error``: the bound claimed on the error of the model; ``few_tests_certificate`` raises
    ``FewTestsNotShown`` when the tests do not show it.
    """
    known = []
    for t in tests:
        box = list(zip(t.get("from", t["at"]), t.get("to", t["at"]), strict=True))
        a, b = prediction_model(numerical, inputs, box, scale=scale)
        ten = 10 ** digits
        p = Fraction(round((a + b) / 2 * ten), ten)
        u = Fraction(math.ceil(max(p - a, b - p) * ten), ten)
        known.append({**t, "predicted": p, "predictedUncertainty": u})
    keys = ("name", "units", "low", "high", "minSlope", "maxSlope")
    form = few_tests_certificate([{k: i[k] for k in keys if k in i} for i in inputs], known,
                                 max_error=max_error, quantity=quantity, units=units)
    cert = {"kind": "prediction"}
    if quantity is not None:
        cert["quantity"] = quantity
    if units is not None:
        cert["units"] = units
    cert["inputs"] = [{"name": i["name"], "role": i["role"],
                       **{k: _rat(_q(i[k])) for k in ("reference", "low", "high")},
                       **({"units": i["units"]} if "units" in i else {})} for i in inputs]
    cert["numerical"] = numerical
    if scale != 1:
        cert["scale"] = _rat(_q(scale))
    cert["modelForm"] = form
    for k, v in (("low", low), ("high", high)):
        if v is not None:
            cert[k] = _rat(_q(v))
    return cert
