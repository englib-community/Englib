"""Producer of ``mold-part`` certificates: the surface of a part, as a triangle mesh, can be made in
a two-part mould that opens along a direction. The checker verifies the mesh itself (closed,
oriented, every face drafted and facing the way of its half of the mould); this module puts the
mesh and the mould into the certificate."""

from __future__ import annotations

import math
import re
import struct
from fractions import Fraction

from ._common import exact_number, fraction_text

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = ["mold_part_certificate", "draft_sine", "read_stl", "suggest_pull"]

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
                          min_draft_sine=None, no_pinch=False, no_crossing=False,
                          min_wall=None) -> dict:
    """A ``mold-part`` certificate.

    ``vertices``: the points ``(x, y, z)`` in mm, at most three decimals. ``triangles``: triples of
    indices into it, in the order that goes counter-clockwise as seen from outside the part.
    ``pull``: the direction in which the upper half of the mould is pulled, a vector of whole
    numbers (the lower half goes the other way). ``parting_point``: a point of the plane of parting
    (perpendicular to ``pull``), in mm. The least draft is given in degrees (``min_draft_degrees``,
    which is turned into a sine rounded up, see :func:`draft_sine`) or as a sine
    (``min_draft_sine``).

    Three more checks are asked for by name: ``no_pinch`` (no vertex where two rings of triangles
    meet), ``no_crossing`` (no two triangles without a corner in common meet) and ``min_wall``
    (in mm, at most three decimals: from the centre of each triangle, the segment of that length
    going into the part meets no other triangle; one segment for each triangle, not a proof that
    the wall is thick everywhere)."""
    if (min_draft_degrees is None) == (min_draft_sine is None):
        raise ValueError("give the draft either in degrees or as a sine")
    if any(len(v) != 3 for v in vertices) or any(len(t) != 3 for t in triangles):
        raise ValueError("a vertex has three coordinates and a triangle three vertices")
    if len(pull) != 3 or any(Fraction(exact_number(p)).denominator != 1 for p in pull):
        raise ValueError("pull: three whole numbers")
    sine = draft_sine(min_draft_degrees) if min_draft_degrees is not None else _n(min_draft_sine)
    cert = {"kind": "mold-part", "unit": "mm",
            "mesh": {"vertices": [[_n(c) for c in v] for v in vertices],
                     "triangles": [[int(i) for i in t] for t in triangles]},
            "pull": [_n(p) for p in pull], "partingPoint": [_n(c) for c in parting_point],
            "minDraftSine": sine}
    if no_pinch:
        cert["noPinch"] = True
    if no_crossing:
        cert["noCrossing"] = True
    if min_wall is not None:
        cert["minWall"] = _n(min_wall)
    return cert


#: The size of a record of a binary STL file: the normal, three vertices (float32) and two bytes.
_STL_RECORD = 50
#: The size of the header of a binary STL file, with the count of triangles.
_STL_HEADER = 84


def _round_mm(x, decimals):
    """The float ``x`` as an exact number of mm, rounded to ``decimals`` decimals."""
    scale = 10 ** decimals
    return Fraction(round(Fraction(x) * scale), scale)


def read_stl(source, *, decimals=3):
    """The mesh of an STL file, ready for :func:`mold_part_certificate`: ``(vertices, triangles)``.

    ``source`` is the path of the file or its bytes, binary or text (ASCII). The coordinates are
    taken as mm and **rounded to** ``decimals`` **decimals** (3, a micrometre, is what the checker
    reads); points that are equal after the rounding become one vertex, which joins the triangles
    that the file keeps apart. The certificate then speaks of the rounded mesh, within half a
    micrometre of the file. A triangle that the rounding makes degenerate (two equal vertices) is
    dropped; if that leaves a hole, the checker finds that the surface is not closed. The order of
    the vertices of a triangle is the one of the file (the right
    hand rule, counter-clockwise from outside); the normals of the file are ignored.
    """
    data = source if isinstance(source, (bytes, bytearray)) else open(source, "rb").read()
    corners = _stl_binary(data) if _is_binary_stl(data) else _stl_text(data)
    index = {}
    vertices = []
    triangles = []
    for tri in corners:
        ids = []
        for p in tri:
            key = tuple(_round_mm(c, decimals) for c in p)
            if key not in index:
                index[key] = len(vertices)
                vertices.append(key)
            ids.append(index[key])
        if len(set(ids)) == 3:
            triangles.append(ids)
    return [[fraction_text(c) for c in v] for v in vertices], triangles


def _is_binary_stl(data):
    """Whether the bytes are a binary STL file: its size is that of its count of triangles."""
    if len(data) < _STL_HEADER:
        return False
    (count,) = struct.unpack_from("<I", data, _STL_HEADER - 4)
    return len(data) == _STL_HEADER + count * _STL_RECORD


def _stl_binary(data):
    """The triangles (three points of three floats) of a binary STL file."""
    (count,) = struct.unpack_from("<I", data, _STL_HEADER - 4)
    for i in range(count):
        v = struct.unpack_from("<12f", data, _STL_HEADER + i * _STL_RECORD)
        yield [v[3:6], v[6:9], v[9:12]]


_STL_VERTEX = re.compile(rb"vertex\s+(\S+)\s+(\S+)\s+(\S+)")


def _stl_text(data):
    """The triangles of an ASCII STL file: three ``vertex`` lines for each ``facet``."""
    points = [tuple(Fraction(c.decode()) for c in m.groups()) for m in _STL_VERTEX.finditer(data)]
    if not points or len(points) % 3:
        raise ValueError("not an STL file: no vertices, or their number is not a multiple of 3")
    for i in range(0, len(points), 3):
        yield points[i:i + 3]


def _cross(u, v):
    """The cross product of two integer vectors."""
    return (u[1] * v[2] - u[2] * v[1], u[2] * v[0] - u[0] * v[2], u[0] * v[1] - u[1] * v[0])


def _dot(u, v):
    return u[0] * v[0] + u[1] * v[1] + u[2] * v[2]


def _try_pull(points, tris, normals, d, sine):
    """The parting point for the pull ``d`` if the checker's test of the faces would pass, else
    ``None``. The test is the one of the checker: the face has a draft (``sine² |n|² |d|² <=
    (n.d)²``, which needs ``n.d != 0``), the faces that face up are above the plane of parting and
    the faces that face down below it; the plane goes through the highest corner of the faces that
    face down."""
    dd = _dot(d, d)
    low_up = None          # the lowest corner height of the faces that face up
    high_down = None       # the highest corner of the faces that face down, and where it is
    for tri, n in zip(tris, normals):
        nd = _dot(n, d)
        if nd == 0 or sine * sine * _dot(n, n) * dd > nd * nd:
            return None
        heights = [_dot(points[i], d) for i in tri]
        if nd > 0:
            low = min(heights)
            low_up = low if low_up is None else min(low_up, low)
        else:
            k = max(range(3), key=lambda j: heights[j])
            if high_down is None or heights[k] > high_down[0]:
                high_down = (heights[k], tri[k])
    if low_up is None or high_down is None or high_down[0] > low_up:
        return None
    return high_down[1]


def suggest_pull(vertices, triangles, *, min_draft_degrees=None, min_draft_sine=None,
                 candidates=None, largest_faces=20):
    """A pull direction and a point of the plane of parting that the checker will accept, or
    ``None``: ``{"pull": (x, y, z), "parting_point": (x, y, z)}``, ready for
    :func:`mold_part_certificate`. The directions tried are the axes (``candidates``, a list of
    vectors of whole numbers, replaces them) and the normals of the ``largest_faces`` biggest faces.
    The mesh must be closed and oriented (the checker says if it is not): this function only looks
    for the direction, and the certificate is checked as always, so a wrong suggestion cannot be
    accepted."""
    if (min_draft_degrees is None) == (min_draft_sine is None):
        raise ValueError("give the draft either in degrees or as a sine")
    sine = Fraction(draft_sine(min_draft_degrees) if min_draft_degrees is not None
                    else _n(min_draft_sine))
    scale = 1000
    points = [tuple(int(Fraction(exact_number(c)) * scale) for c in v) for v in vertices]
    tris = [tuple(int(i) for i in t) for t in triangles]
    normals = []
    for a, b, c in tris:
        u = tuple(points[b][k] - points[a][k] for k in range(3))
        w = tuple(points[c][k] - points[a][k] for k in range(3))
        normals.append(_cross(u, w))
    if candidates is None:
        biggest = sorted(range(len(tris)), key=lambda i: -_dot(normals[i], normals[i]))
        candidates = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
        for i in biggest[:largest_faces]:
            g = math.gcd(math.gcd(abs(normals[i][0]), abs(normals[i][1])), abs(normals[i][2]))
            if g:
                candidates.append(tuple(c // g for c in normals[i]))
    for d in dict.fromkeys(tuple(int(c) for c in d) for d in candidates):
        k = _try_pull(points, tris, normals, d, sine)
        if k is not None:
            return {"pull": d, "parting_point": tuple(Fraction(c, scale) for c in points[k])}
    return None
