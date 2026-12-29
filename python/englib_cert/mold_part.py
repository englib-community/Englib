"""Producer of ``mold-part`` certificates: the surface of a part, as a triangle mesh, can be made in
a two-part mould that opens along a direction. The checker verifies the mesh itself (closed,
oriented, every face drafted and facing the way of its half of the mould); this module puts the
mesh and the mould into the certificate."""

from __future__ import annotations

import math
from fractions import Fraction

from ._common import exact_number, fraction_text

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = ["mold_part_certificate", "draft_sine"]

#: The digits kept by :func:`draft_sine`: the sine is rounded up to a multiple of 10⁻⁶.
_SINE_DIGITS = 1000000


def draft_sine(degrees):
    """The sine of a draft angle, in degrees, **rounded up** to six decimals, as a certificate
    number. A face with at least this sine is drafted by at least the angle: rounding down would
    accept a face a little too steep. For example ``draft_sine(1)`` is ``0.017453``."""
    deg = float(exact_number(degrees))
    if not 0 <= deg <= 90:
        raise ValueError("the draft angle is from 0 to 90 degrees")
    if deg == 0:
        return fraction_text(Fraction(0))
    # the float sine is within 2e-16 of the true one: a margin of 1e-9 covers it
    up = math.ceil((math.sin(math.radians(deg)) + 1e-9) * _SINE_DIGITS)
    return fraction_text(Fraction(min(up, _SINE_DIGITS), _SINE_DIGITS))


def _n(x):
    """A number of the certificate, exact (``"0.68"`` stays 0.68, a float is read as written)."""
    return fraction_text(exact_number(x))


def mold_part_certificate(vertices, triangles, *, pull, parting_point, min_draft_degrees=None,
                          min_draft_sine=None) -> dict:
    """A ``mold-part`` certificate.

    ``vertices``: the points ``(x, y, z)`` in mm, at most three decimals. ``triangles``: triples of
    indices into it, in the order that goes counter-clockwise as seen from outside the part.
    ``pull``: the direction in which the upper half of the mould is pulled, a vector of whole
    numbers (the lower half goes the other way). ``parting_point``: a point of the plane of parting
    (perpendicular to ``pull``), in mm. The least draft is given in degrees (``min_draft_degrees``,
    which is turned into a sine rounded up, see :func:`draft_sine`) or as a sine
    (``min_draft_sine``)."""
    if (min_draft_degrees is None) == (min_draft_sine is None):
        raise ValueError("give the draft either in degrees or as a sine")
    if any(len(v) != 3 for v in vertices) or any(len(t) != 3 for t in triangles):
        raise ValueError("a vertex has three coordinates and a triangle three vertices")
    if len(pull) != 3 or any(Fraction(exact_number(p)).denominator != 1 for p in pull):
        raise ValueError("pull: three whole numbers")
    sine = draft_sine(min_draft_degrees) if min_draft_degrees is not None else _n(min_draft_sine)
    return {"kind": "mold-part", "unit": "mm",
            "mesh": {"vertices": [[_n(c) for c in v] for v in vertices],
                     "triangles": [[int(i) for i in t] for t in triangles]},
            "pull": [_n(p) for p in pull], "partingPoint": [_n(c) for c in parting_point],
            "minDraftSine": sine}
