- **`mesh-quality`**: no element of a mesh is inverted, and its angles (dihedral angles for
  tetrahedra) and edges are within the claimed bounds.
  - Shapes: triangles, bilinear quadrilaterals and tetrahedra.
  - Proved: a quadrilateral whose Jacobian is positive at its four corners has a positive
    Jacobian everywhere, being the bilinear interpolation of its corner values.
  - Angles are claimed in degrees and tested exactly, by squaring, against proved bounds on
    `cos`.
  - Speed: each element is scaled to integers by a common denominator of its corners, so
    binary64 coordinates cost little. One million triangles with both angle claims take about
    1 minute of CPU time (`Core.FiniteElement.Quality`).
  - Python: `mesh_quality_certificate` and `mesh_measures`; example `mesh_quality.py`.
