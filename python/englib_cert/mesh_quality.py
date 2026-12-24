"""The ``mesh-quality`` certificate: elements not inverted, bounds on angles and edge lengths.

A mesh is a list of ``nodes`` (``[x, y]``, or ``[x, y, z]`` for tetrahedra) and a list of
``elements``, each the node indices of its corners: triangles and quadrilaterals
counterclockwise, tetrahedra with corners 0, 1, 2 counterclockwise seen from corner 3.

``mesh_measures`` computes in floating point the smallest and largest angle (dihedral angles at
the edges, for tetrahedra) and the longest edge. ``mesh_quality_certificate`` writes the claims;
the Lean checker tests them exactly (``Englib.Core.FiniteElement.Quality``). Float coordinates
are written as the exact values of the binary64 numbers, so the certificate is about the mesh the
program holds. For a large mesh, put the arrays in files (``array_file``).
"""

from __future__ import annotations

import math
from fractions import Fraction

from ._common import _rat

__all__ = ["mesh_measures", "mesh_quality_certificate"]

_SHAPES = {"triangle": (3, 2), "quadrilateral": (4, 2), "tetrahedron": (4, 3)}
_TET_EDGES = [(0, 1, 2, 3), (0, 2, 3, 1), (0, 3, 1, 2), (1, 2, 0, 3), (1, 3, 2, 0), (2, 3, 0, 1)]
#: Claims computed from the mesh are rounded outward to this step (degrees, and edge lengths
#: relative to the longest edge), after a margin for the floating-point computation.
_ANGLE_STEP = Fraction(1, 10)
_EDGE_STEP = Fraction(1, 1000)


def _sub(p, q):
    return [a - b for a, b in zip(p, q)]


def _cross(u, v):
    return [u[1] * v[2] - u[2] * v[1], u[2] * v[0] - u[0] * v[2], u[0] * v[1] - u[1] * v[0]]


def _angle(u, v):
    d = sum(a * b for a, b in zip(u, v))
    n = math.sqrt(sum(a * a for a in u) * sum(b * b for b in v))
    return math.degrees(math.acos(max(-1.0, min(1.0, d / n)))) if n > 0 else 0.0


def _pairs(shape, P):
    if shape == "tetrahedron":
        return [(_cross(_sub(P[b], P[a]), _sub(P[c], P[a])),
                 _cross(_sub(P[b], P[a]), _sub(P[d], P[a]))) for a, b, c, d in _TET_EDGES]
    n = len(P)
    return [(_sub(P[(i + 1) % n], P[i]), _sub(P[(i - 1) % n], P[i])) for i in range(n)]


def _edges(shape, P):
    if shape == "tetrahedron":
        return [_sub(P[b], P[a]) for a, b, _, _ in _TET_EDGES]
    return [_sub(P[(i + 1) % len(P)], P[i]) for i in range(len(P))]


def mesh_measures(shape, nodes, elements):
    """The smallest angle, the largest angle (degrees) and the longest edge, in floating point.

    Not trusted: the certificate's claims are tested exactly by the checker."""
    if shape not in _SHAPES:
        raise ValueError(f"shape: one of {sorted(_SHAPES)}")
    lo, hi, edge = 180.0, 0.0, 0.0
    for e in elements:
        P = [[float(x) for x in nodes[i]] for i in e]
        for u, v in _pairs(shape, P):
            a = _angle(u, v)
            lo, hi = min(lo, a), max(hi, a)
        for u in _edges(shape, P):
            edge = max(edge, math.sqrt(sum(a * a for a in u)))
    return lo, hi, edge


def _exact(x):
    return Fraction(x)  # a float is taken as the exact value of its binary64 number


def mesh_quality_certificate(shape, nodes, elements, min_angle=None, max_angle=None,
                             max_edge=None, name=None):
    """A ``mesh-quality`` certificate.

    ``min_angle``, ``max_angle`` (degrees) and ``max_edge`` are the claims, or ``True`` for the
    values of ``mesh_measures`` rounded outward (angles to 0.1°, the edge to 0.1 % of it). The
    Jacobians are always checked."""
    if shape not in _SHAPES:
        raise ValueError(f"shape: one of {sorted(_SHAPES)}")
    k, dim = _SHAPES[shape]
    for j, e in enumerate(elements):
        if len(e) != k:
            raise ValueError(f"elements[{j}]: {k} corners expected")
    if True in (min_angle, max_angle, max_edge):
        lo, hi, edge = mesh_measures(shape, nodes, elements)
        if min_angle is True:
            m = math.floor((Fraction(lo) - Fraction(1, 10**6)) / _ANGLE_STEP)
            min_angle = max(m, 1) * _ANGLE_STEP
        if max_angle is True:
            m = math.ceil((Fraction(hi) + Fraction(1, 10**6)) / _ANGLE_STEP)
            max_angle = min(m * _ANGLE_STEP, 180 - _ANGLE_STEP)
        if max_edge is True:
            target = Fraction(edge) * (1 + _EDGE_STEP)
            q = Fraction(10) ** (3 - math.floor(math.log10(edge)))  # four significant digits
            max_edge = Fraction(math.ceil(target * q)) / q
    cert = {"kind": "mesh-quality", "shape": shape,
            "nodes": [[_rat(_exact(x)) for x in p[:dim]] for p in nodes],
            "elements": [list(e) for e in elements]}
    for key, v in (("minAngle", min_angle), ("maxAngle", max_angle), ("maxEdge", max_edge)):
        if v is not None:
            cert[key] = _rat(Fraction(v))
    if name is not None:
        cert["name"] = name
    return cert
