#!/usr/bin/env python3
"""Mesh quality: no inverted element, angles and edges within bounds. All data are invented.

Three meshes, as a mesh generator would hand them to a solver:
- triangles on a quarter of a ring (radii 1 and 2): its nodes on the arcs come from cos and sin
  in binary64, and the certificate holds their exact values;
- quadrilaterals on the same ring (bilinear elements: their Jacobian is shown positive at the
  four corners, so it is on the whole element);
- tetrahedra filling a cube, six to each small cube, with bounds on their dihedral angles.

Results:
- accepted: the three meshes, with the angle and edge bounds computed from them, rounded
  outward;
- refused: a quadrilateral pulled out of shape by a moved node (not convex: its Jacobian is
  negative at a corner);
- refused: a triangle with its corners in the wrong order (inverted);
- refused: a smallest angle claimed 1° higher than it is.

Usage:
    python3 mesh_quality.py            # build, check, print a summary
    python3 mesh_quality.py --write    # also refresh examples/certificates/

Question: Is any element of my mesh inverted or badly shaped?
Topic: How wrong can a computer model be?
"""

from __future__ import annotations

import json
import math
import sys
from fractions import Fraction

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, mesh_measures, mesh_quality_certificate

#: Divisions of the ring: around (angle) and across (radius); of the cube along each side.
N_THETA, N_R, N_CUBE = 12, 4, 3


def ring():
    """Nodes of the quarter ring, and its quadrilaterals (counterclockwise)."""
    nodes = [[r * math.cos(t), r * math.sin(t)]
             for i in range(N_R + 1) for j in range(N_THETA + 1)
             for r, t in [(1 + i / N_R, math.pi / 2 * j / N_THETA)]]
    at = lambda i, j: i * (N_THETA + 1) + j  # noqa: E731
    quads = [[at(i, j), at(i + 1, j), at(i + 1, j + 1), at(i, j + 1)]
             for i in range(N_R) for j in range(N_THETA)]
    return nodes, quads


def cube():
    """Nodes of the unit cube and its tetrahedra (six to each small cube, around a diagonal)."""
    n = N_CUBE
    nodes = [[Fraction(x, n), Fraction(y, n), Fraction(z, n)]
             for x in range(n + 1) for y in range(n + 1) for z in range(n + 1)]
    at = lambda x, y, z: (x * (n + 1) + y) * (n + 1) + z  # noqa: E731
    paths = [(0, 1, 2), (0, 2, 1), (1, 0, 2), (1, 2, 0), (2, 0, 1), (2, 1, 0)]
    tets = []
    for x in range(n):
        for y in range(n):
            for z in range(n):
                for p in paths:
                    c, pts = [x, y, z], [at(x, y, z)]
                    for axis in p:
                        c[axis] += 1
                        pts.append(at(*c))
                    tets.append(pts)
    # orient each tetrahedron: corners 0, 1, 2 counterclockwise seen from corner 3
    out = []
    for t in tets:
        P = [nodes[i] for i in t]
        u, v, w = ([P[k][d] - P[0][d] for d in range(3)] for k in (1, 2, 3))
        vol = (u[1] * v[2] - u[2] * v[1]) * w[0] + (u[2] * v[0] - u[0] * v[2]) * w[1] + \
            (u[0] * v[1] - u[1] * v[0]) * w[2]
        out.append(t if vol > 0 else [t[1], t[0], t[2], t[3]])
    return nodes, out


NODES, QUADS = ring()
TRIS = [t for q in QUADS for t in ([q[0], q[1], q[2]], [q[0], q[2], q[3]])]
CNODES, TETS = cube()

GOOD = {
    "mesh_quality_ring_triangles": mesh_quality_certificate(
        "triangle", NODES, TRIS, min_angle=True, max_angle=True, max_edge=True,
        name="quarter ring, triangles"),
    "mesh_quality_ring_quads": mesh_quality_certificate(
        "quadrilateral", NODES, QUADS, min_angle=True, max_angle=True,
        name="quarter ring, quadrilaterals"),
    "mesh_quality_cube_tets": mesh_quality_certificate(
        "tetrahedron", CNODES, TETS, min_angle=True, max_angle=True, max_edge=True,
        name="unit cube, tetrahedra")}

#: Corner 2 of one quadrilateral pulled 70 % of the way to corner 0, inside the triangle of the
#: other three corners: the element is no longer convex.
BENT = [list(p) for p in NODES]
P0, k = NODES[QUADS[5][0]], QUADS[5][2]
BENT[k] = [a + 0.3 * (b - a) for a, b in zip(P0, NODES[k])]
LO = mesh_measures("triangle", NODES, TRIS)[0]
BAD = {
    "mesh_quality_ring_bent_quad": mesh_quality_certificate(
        "quadrilateral", BENT, QUADS, name="quarter ring, one node moved"),
    "mesh_quality_ring_inverted": mesh_quality_certificate(
        "triangle", NODES, TRIS[:7] + [[TRIS[7][1], TRIS[7][0], TRIS[7][2]]] + TRIS[8:],
        name="quarter ring, one triangle inverted"),
    "mesh_quality_ring_angle": mesh_quality_certificate(
        "triangle", NODES, TRIS, min_angle=math.floor(LO) + 1,
        name="quarter ring, smallest angle overclaimed")}


def main() -> int:
    for name, (shape, n, e) in {"ring triangles": ("triangle", NODES, TRIS),
                                "ring quadrilaterals": ("quadrilateral", NODES, QUADS),
                                "cube tetrahedra": ("tetrahedron", CNODES, TETS)}.items():
        lo, hi, h = mesh_measures(shape, n, e)
        print(f"{name:22s} {len(e):4d} elements, angles {lo:6.2f}° to {hi:6.2f}°, "
              f"longest edge {h:.4f}")
    ok_all = True
    results = check(list(GOOD.values()) + list(BAD.values()))
    names = list(GOOD) + [f"(should fail) {k}" for k in BAD]
    for name, res in zip(names, results):
        print(f"{name:48s} {res.verdict if res.ok else 'REFUSED: ' + str(res.error)[:110]}")
        ok_all &= res.ok != name.startswith("(should fail)")
    if "--write" in sys.argv:
        out = ENGLIB_HOME / "examples" / "certificates"
        for prefix, certs in (("valid", GOOD), ("invalid", BAD)):
            for name, c in certs.items():
                (out / f"{prefix}_{name}.json").write_text(json.dumps(c) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
