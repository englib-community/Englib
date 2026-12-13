"""Producers of the certificates of the fluidthermal field (split out of the former single __init__.py;
the public names are re-exported by englib_cert). New producers go in a file of their own."""

from __future__ import annotations


import math
from fractions import Fraction

from ._common import (  # noqa: F401
    _parameters,
    _rat,
    _root_up,
)

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "heat_exchanger_certificate",
    "pipe_loss_certificate",
    "pump_bracket",
    "pump_certificate",
]


def pump_bracket(*, shutoff, fall, static, loss, curve_error=0, pipe_error=0, digits: int = 6
                 ) -> tuple[Fraction, Fraction]:
    """A bracket of the flow where the pump curve ``shutoff - fall Q²`` meets the pipes
    ``static + loss Q²``, errors included, rounded outwards."""
    shutoff, fall, static, loss = (Fraction(x) for x in (shutoff, fall, static, loss))
    err = Fraction(curve_error) + Fraction(pipe_error)
    if fall + loss <= 0:
        raise ValueError("fall and loss must not both be zero")
    low = (shutoff - static - err) / (fall + loss)
    if low <= 0:
        raise ValueError("the pump may give no flow")
    s = 10 ** digits
    lo = Fraction(math.isqrt(low.numerator * s * s // low.denominator), s)
    return lo, _root_up((shutoff - static + err) / (fall + loss), digits)


def pump_certificate(*, shutoff, fall, curve_error, static, loss, pipe_error, suction,
                     suction_loss, required, margin, weight, efficiency, motor, tests,
                     bracket=None, conditions=None) -> dict:
    """A ``pump`` certificate, in consistent units (heads in length of fluid). ``tests`` is a
    list of dictionaries of parameters; each gives at least ``flow``. The checker refuses a
    flow outside the tests. ``bracket`` is computed when not given."""
    lo, hi = bracket or pump_bracket(shutoff=shutoff, fall=fall, static=static, loss=loss,
                                     curve_error=curve_error, pipe_error=pipe_error)
    data = {"shutoff": shutoff, "fall": fall, "curveError": curve_error, "static": static,
            "loss": loss, "pipeError": pipe_error, "suction": suction,
            "suctionLoss": suction_loss, "required": required, "margin": margin,
            "weight": weight, "efficiency": efficiency, "motor": motor, "lo": lo, "hi": hi}
    return {"kind": "pump", **{k: _rat(Fraction(x)) for k, x in data.items()},
            "tests": [_parameters(t) for t in tests], "conditions": _parameters(conditions or {})}


def pipe_loss_certificate(*, friction, length, diameter, roughness, speed, viscosity, gravity,
                          allowed, tests, conditions=None) -> dict:
    """A ``pipe-loss`` certificate, in consistent units. ``friction`` is an upper bound of the
    Darcy friction factor, found by the tests; each test gives at least ``reynolds`` and
    ``roughness`` (relative). The checker refuses a pipe outside the tests."""
    data = {"friction": friction, "length": length, "diameter": diameter, "roughness": roughness,
            "speed": speed, "viscosity": viscosity, "gravity": gravity, "allowed": allowed}
    return {"kind": "pipe-loss", **{k: _rat(Fraction(x)) for k, x in data.items()},
            "tests": [_parameters(t) for t in tests], "conditions": _parameters(conditions or {})}


def heat_exchanger_certificate(arrangement, *, hot_flow, cold_flow, conductance, hot, cold,
                               needed, tests, conditions=None) -> dict:
    """A ``heat-exchanger`` certificate. ``arrangement`` is ``"parallel"`` or ``"counter"``;
    flows are heat capacity flows; each test gives at least ``hotFlow``, ``coldFlow``, ``hot``
    and ``cold``. The checker refuses a use outside the tests."""
    data = {"hotFlow": hot_flow, "coldFlow": cold_flow, "conductance": conductance, "hot": hot,
            "cold": cold, "needed": needed}
    return {"kind": "heat-exchanger", "arrangement": arrangement,
            **{k: _rat(Fraction(x)) for k, x in data.items()},
            "tests": [_parameters(t) for t in tests], "conditions": _parameters(conditions or {})}
