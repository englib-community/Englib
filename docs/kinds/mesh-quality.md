# Mesh quality certificates

| `kind` | Claim |
|---|---|
| `"mesh-quality"` | no element of a mesh is inverted, and its angles and edges are within the claimed bounds |

A finite element program maps each element from a reference shape. If the map folds, the element
is inverted and the results are meaningless; very small or very large angles make them less
accurate and the equations harder to solve. Mesh generators and solvers check this in floating
point. A `mesh-quality` certificate states it for a whole mesh, and the checker tests every
element exactly.

**The mesh.** `shape` is `"triangle"`, `"quadrilateral"` or `"tetrahedron"`. `nodes` are the
points, `[x, y]`, or `[x, y, z]` for tetrahedra. Each entry of `elements` lists the corners of
one element, as indices into `nodes`: triangles and quadrilaterals counterclockwise, tetrahedra
with corners 0, 1, 2 counterclockwise seen from corner 3. For a large mesh, `nodes` and
`elements` can be arrays in files (`.npy`, see [arrays in files](../certificate-format.md)):
float coordinates are then read as the exact values of their binary numbers.

**The claims.** The Jacobians are always checked. Optional: `minAngle` and `maxAngle` in degrees
(strictly between 0 and 180), and `maxEdge`. The angles are those at the corners of triangles
and quadrilaterals, and the dihedral angles at the six edges of tetrahedra (the angles between
their faces). Schema: [`schemas/mesh-quality.schema.json`](../../schemas/mesh-quality.schema.json);
definitions: `Englib/Core/FiniteElement/Quality.lean`,
`Englib/Cert/Core/FiniteElement/MeshQuality.lean`.

**What the checker tests**, exactly, with fractions, element by element:
- the Jacobian determinant is positive: twice the area of a triangle, six times the volume of a
  tetrahedron, and for a quadrilateral its value at each of the four corners;
- for each angle between vectors `u` and `v`, `u · v ≤ c |u| |v|` with `c` a proved lower bound
  of `cos minAngle`, and `u · v ≥ c' |u| |v|` with `c'` an upper bound of `cos maxAngle`, both
  compared by squaring, without square roots;
- each edge squared is at most `maxEdge²`.

**What it proves** (`VerifiedMesh.jac_pos`, `quad_pos`, `angle_ge`, `angle_le`, `edge_le`):
every element has a positive Jacobian; the bilinear map of each quadrilateral has a positive
Jacobian at every point of the element, not only at its corners (the Jacobian of a bilinear map
is the bilinear interpolation of its corner values, `MeshQuality.quadJac_eq`); every angle lies
between `minAngle` and `maxAngle`; and every edge is at most `maxEdge` long.

**Not checked:** that the elements cover the intended region without overlapping (for
triangles, `tri-error` checks it), that neighbouring elements share their sides, and that the
mesh is fine enough for some accuracy (error estimates such as `tri-error` and
`elastic-tri-error` check that). Elements with curved sides or midside nodes, and hexahedra,
are not covered: their Jacobian is not determined by its values at the corners.

**Cost.** The checker tests the elements independently, on several cores. Each element's
corners are first multiplied by a common denominator of their coordinates, so that every test
runs on integers: the signs and angles do not change, and binary64 coordinates stay cheap. The
work grows linearly with the number of elements. Measured on a quarter ring meshed with
triangles, nodes and elements in `.npy` files, with both angle claims: 10 000 triangles take
0.6 s of CPU time, 100 000 take 6.4 s, and 1 000 000 take 62 s with a peak memory of 520 MB
(most of it the arrays turned into text for the parser).

**Producer.** `mesh_quality_certificate` in `python/englib_cert/mesh_quality.py`; with
`min_angle=True` (and the same for `max_angle`, `max_edge`) it claims the values computed from
the mesh, rounded outward. `mesh_measures` gives them in floating point. Example:
`examples/python/mesh_quality.py`.
