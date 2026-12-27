"""The ``crack-growth`` certificate: a crack that grows by Paris' law,
``da/dN = C (Y ΔS √(π a)) ** m``, does not pass a critical size within a number of cycles, for every
value in given ranges.

The certificate holds the law and the ranges; the Lean checker bounds the growth on small steps of
the crack size and adds the cycles they need (``Englib.Materials.CrackGrowth``).
``crack_growth_cycles`` computes the usual integral in floating point, at one value of each input:
an estimate, not trusted.
"""

from __future__ import annotations

import math
from fractions import Fraction

from ._common import _rat
from .core import _inputs, _tree, formula_value

__all__ = ["crack_growth_certificate", "crack_growth_cycles"]

#: Intervals of Simpson's rule in ``crack_growth_cycles`` (in the logarithm of the size).
SIMPSON = 2000


def _pair(x):
    """A range as two exact numbers; a single number is a range of one value."""
    lo, hi = x if isinstance(x, (tuple, list)) else (x, x)
    return [_rat(Fraction(repr(v)) if isinstance(v, float) else Fraction(v)) for v in (lo, hi)]


def crack_growth_certificate(geometry, *, stress_range, constant, exponent, first_size,
                             critical_size, cycles, inputs=(), step=None, max_stress=None,
                             toughness=None, name=None):
    """A ``crack-growth`` certificate.

    ``geometry`` is the factor ``Y``: a number, or a formula built with ``inp(0)`` (the crack size),
    ``inp(1)``, ... (``inputs``, each ``(name, lo, hi)``), which may read a ``table``. The other
    arguments are numbers or pairs ``(least, greatest)``; a float is read as it is printed (0.1 is
    1/10). Units: one unit of length for the sizes and for the growth per cycle that ``constant``
    gives, with the stress intensity in the unit of stress times the root of that length.
    ``max_stress`` and ``toughness`` (both or none) ask that the crack also stays below
    fracture."""
    from ._common import Formula
    cert = {"kind": "crack-growth", "geometry": _tree(Formula._w(geometry))}
    if inputs:
        cert["inputs"] = _inputs(inputs)
    cert.update(stressRange=_pair(stress_range), constant=_pair(constant),
                exponent=_pair(exponent), firstSize=_pair(first_size),
                criticalSize=_pair(critical_size)[0], cycles=int(cycles))
    if step is not None:
        cert["step"] = _pair(step)[0]
    if (max_stress is None) != (toughness is None):
        raise ValueError("max_stress, toughness: give both or none")
    if toughness is not None:
        cert["maxStress"] = _pair(max_stress)
        cert["toughness"] = _pair(toughness)[0]
    if name is not None:
        cert["name"] = name
    return cert


def crack_growth_cycles(geometry, *, stress_range, constant, exponent, first_size, critical_size,
                        inputs=()):
    """The integral of ``da / (C ΔK ** m)`` from the first to the critical size in floating point,
    at one value of each input (``inputs``: the values of ``inp(1)``, ...). Not trusted: the checker
    proves a bound from below."""
    from ._common import Formula
    y = Formula._w(geometry)

    def f(t):                                 # the integrand in t = log a
        a = math.exp(t)
        k = formula_value(y, [a, *map(float, inputs)]) * stress_range * math.sqrt(math.pi * a)
        return a / (constant * k ** exponent)

    lo, hi = math.log(first_size), math.log(critical_size)
    h = (hi - lo) / SIMPSON
    inner = sum((4 if i % 2 else 2) * f(lo + i * h) for i in range(1, SIMPSON))
    return (f(lo) + inner + f(hi)) * h / 3
