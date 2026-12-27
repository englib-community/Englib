"""Exact numbers, and the number formats of computers.

Two readings of a number live here, and they must not be mixed up:

- ``written``: a number that a person wrote in a claim or a range. The float ``0.1`` counts as the
  decimal it prints as, 1/10;
- ``exact``: a number that a program holds. The float ``0.1`` is the fraction that is stored,
  a little more than 1/10.
"""

from __future__ import annotations

import math
from fractions import Fraction

from englib_cert.neural_net import FORMATS


def written(x) -> Fraction:
    """A number as an exact fraction: a float is read as the decimal it prints as."""
    if isinstance(x, Fraction):
        return x
    if isinstance(x, bool):
        return Fraction(int(x))
    if isinstance(x, int):
        return Fraction(x)
    if isinstance(x, str):
        return Fraction(x)
    if hasattr(x, "item"):          # numpy scalar
        x = x.item()
    if isinstance(x, int):
        return Fraction(x)
    x = float(x)
    if x != x or x in (float("inf"), float("-inf")):
        raise ValueError("a number is NaN or infinite")
    return Fraction(repr(x))


def exact(x) -> Fraction:
    """The number that a program holds, as a fraction. Raises ``TypeError`` for what is not a real
    number and ``ValueError`` for NaN and infinities."""
    if isinstance(x, (str, bytes, complex)) or x is None:
        raise TypeError(f"{x!r} is not a number")
    try:
        if isinstance(x, (int, float, Fraction)):
            return Fraction(x)
        if getattr(x, "shape", ()) != ():
            raise TypeError(f"one number is expected, not an array of shape {x.shape}")
        if hasattr(x, "as_integer_ratio"):      # numpy floats, Decimal
            return Fraction(*x.as_integer_ratio())
        return exact(x.item())                  # numpy integers, tensors of one number
    except (OverflowError, ValueError) as e:
        raise ValueError(f"{x!r} is not a finite number") from e
    except (AttributeError, RecursionError) as e:
        raise TypeError(f"{x!r} is not a number") from e


def show(x) -> str:
    """A number for messages: 6 significant digits."""
    try:
        s = f"{float(x):.6g}"
    except OverflowError:
        return str(x)
    return str(int(float(s))) if "e+" in s and abs(float(s)) < 1e15 else s     # 235000000


def text(x: Fraction) -> str:
    """The canonical text of a fraction: ``"n/d"`` in lowest terms, ``"n"`` for an integer."""
    return str(x.numerator) if x.denominator == 1 else f"{x.numerator}/{x.denominator}"


def inside_doubles(low: Fraction, high: Fraction) -> tuple[float, float]:
    """The least double at or above ``low`` and the greatest at or below ``high``: for a double
    ``x``, ``low <= x <= high`` exactly when it is between these two."""
    a, b = float(low), float(high)
    if Fraction(a) < low:
        a = math.nextafter(a, math.inf)
    if Fraction(b) > high:
        b = math.nextafter(b, -math.inf)
    return a, b


def rounder(fmt: str):
    """The function that rounds a double to the format ``fmt``, to nearest, ties to even. Beyond the
    largest number of the format it gives an infinity."""
    if fmt not in FORMATS:
        raise ValueError(f"format {fmt!r}: use one of {', '.join(FORMATS)}")
    if fmt == "binary64":
        return float
    p, emax = FORMATS[fmt]
    least = 2 - emax - p            # the exponent of the spacing of the subnormal numbers
    big = (2 - 2.0 ** (1 - p)) * 2.0 ** emax

    def rnd(x: float) -> float:
        if x == 0 or not math.isfinite(x):
            return x
        e = max(math.frexp(x)[1] - p, least)
        y = math.ldexp(round(math.ldexp(x, -e)), e)
        return y if abs(y) <= big else math.copysign(math.inf, x)
    return rnd


def array_rounder(fmt: str):
    """``rounder`` for numpy arrays of doubles: ``(dtype, function or None)``. A dtype that has the
    format's own operations needs no function."""
    import numpy as np
    native = {"binary16": np.float16, "binary32": np.float32, "binary64": np.float64}
    if fmt in native:
        return native[fmt], None
    p, emax = FORMATS[fmt]
    least, big = 2 - emax - p, (2 - 2.0 ** (1 - p)) * 2.0 ** emax

    def rnd(x):
        e = np.maximum(np.frexp(x)[1] - p, least)
        y = np.ldexp(np.rint(np.ldexp(x, -e)), e)
        return np.where(np.abs(y) <= big, y, np.copysign(np.inf, x))
    return np.float64, rnd
