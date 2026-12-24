/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib

/-!
# Tests: mesh quality certificates (`mesh-quality`)

Checked when `Tests` is built (`lake build Tests` or `lake test`): `#guard` fails the build if
its Boolean is `false`.

The cases: the unit square cut into two triangles (angles 45°, 45°, 90°), the unit square as
one quadrilateral, an arrow-shaped quadrilateral (not convex), and the corner tetrahedron
`(0,0,0), (1,0,0), (0,1,0), (0,0,1)` (dihedral angles 90° at the three edges from the origin,
`arccos (1/√3) ≈ 54.74°` at the three others).
-/

open Englib.Cert

namespace Englib.Tests.MeshQuality

/-- Whether a `mesh-quality` certificate passes. -/
def passes (s : String) : Bool := (verifyMeshJson s).toOption.isSome

/-- A certificate with the given shape, nodes, elements and extra claims (JSON members). -/
def cert (shape nodes elements : String) (extra : String := "") : String :=
  s!"\{\"kind\":\"mesh-quality\",\"shape\":\"{shape}\",\"nodes\":{nodes},\
  \"elements\":{elements}{extra}}"

/-- The unit square as two triangles. -/
def square := "[[0,0],[1,0],[1,1],[0,1]]"

/-- The corner tetrahedron. -/
def corner := "[[0,0,0],[1,0,0],[0,1,0],[0,0,1]]"

-- Triangles: positive, then the angle and edge claims on both sides of the truth.
#guard passes (cert "triangle" square "[[0,1,2],[0,2,3]]")
#guard passes (cert "triangle" square "[[0,1,2],[0,2,3]]" ",\"minAngle\":44.9,\"maxAngle\":90.1")
#guard !passes (cert "triangle" square "[[0,1,2],[0,2,3]]" ",\"minAngle\":45.1")
#guard !passes (cert "triangle" square "[[0,1,2],[0,2,3]]" ",\"maxAngle\":89.9")
#guard passes (cert "triangle" square "[[0,1,2],[0,2,3]]" ",\"maxEdge\":1.4143")
#guard !passes (cert "triangle" square "[[0,1,2],[0,2,3]]" ",\"maxEdge\":1.4142")
-- Corners in the wrong order (inverted), a flat triangle, a missing node, a 3D point.
#guard !passes (cert "triangle" square "[[0,2,1]]")
#guard !passes (cert "triangle" "[[0,0],[1,1],[2,2]]" "[[0,1,2]]")
#guard !passes (cert "triangle" square "[[0,1,4]]")
#guard !passes (cert "triangle" "[[0,0,0],[1,0,0],[0,1,0]]" "[[0,1,2]]")

-- Quadrilaterals: the square passes; an arrow (corner 2 pulled inside) does not.
#guard passes (cert "quadrilateral" square "[[0,1,2,3]]" ",\"minAngle\":89.9,\"maxAngle\":90.1")
#guard !passes (cert "quadrilateral" "[[0,0],[1,0],[0.3,0.3],[0,1]]" "[[0,1,2,3]]")

-- Tetrahedra: dihedral angles between 54.74° and 90°.
#guard passes (cert "tetrahedron" corner "[[0,1,2,3]]" ",\"minAngle\":54.7,\"maxAngle\":90.1")
#guard !passes (cert "tetrahedron" corner "[[0,1,2,3]]" ",\"minAngle\":54.8")
#guard !passes (cert "tetrahedron" corner "[[1,0,2,3]]")

end Englib.Tests.MeshQuality
