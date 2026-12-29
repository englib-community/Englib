/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# A moulded part as a triangle mesh: what is checked

The surface of a part to be made in a two-part mould (injection moulding, casting), as a list of
triangles with corners in whole micrometres. The checker verifies, with whole numbers only:

* **A closed oriented surface.** Every corner is a vertex of the list; every directed edge of a
  triangle is used by exactly one triangle, and its reverse by exactly one other. (Such a mesh has
  every edge in two triangles, which run along it in opposite senses.) The six-fold signed volume
  is positive, so the triangles are ordered counter-clockwise as seen from outside.
* **A pull direction and a parting plane.** The mould opens along the direction `pull`. The
  plane through `parting`, perpendicular to it, divides the part: every triangle is in the
  upper half (no corner below the plane) or in the lower half (no corner above it).
* **Draft.** Every triangle of the upper half faces up (its outward normal makes an acute angle
  with `pull`) and every triangle of the lower half faces down, and the faces are tilted from the
  pull direction by at least the stated angle: `sin² α ≥ s²`, with `s` a rational number.

## What this means, and what it does not

If the surface is closed and does not cross itself, a line parallel to the pull direction enters
and leaves the solid alternately; above the parting plane it can only leave (every triangle faces
up), so it meets the surface at most once there, and the same below. So the upper half of the
mould can be lifted along `pull`, and the lower half along `-pull`, without touching the part: no
undercut. That the surface does **not cross itself**, and that every vertex has a
single ring of triangles around it, are not checked here: `Englib.Manufacturing.Mold.Surface`
has those checks, and a wall test along one segment of each triangle. Not checked: ribs, the
form of the parting surface (it must be a plane), the gate and the cooling, the shrinkage, and
the access of the tools that make the mould.

## Summary

- Contents: a triangle mesh against a closed surface, a pull direction, a parting plane and a draft
- Results: **the mesh is a closed oriented surface; every triangle faces the way of its half of the
  mould and is drafted by at least the stated angle**, with whole numbers only

## Field

ANZSRC 2020 `401408`
-/

@[expose] public section

namespace Englib.Manufacturing.Mold

/-- A point or a vector, in micrometres. -/
structure V3 where
  /-- The first coordinate. -/
  x : Int
  /-- The second coordinate. -/
  y : Int
  /-- The third coordinate. -/
  z : Int
  deriving Inhabited, DecidableEq, Repr

/-- The difference of two points. -/
def V3.sub (a b : V3) : V3 := ⟨a.x - b.x, a.y - b.y, a.z - b.z⟩

/-- The scalar product. -/
def V3.dot (a b : V3) : Int := a.x * b.x + a.y * b.y + a.z * b.z

/-- The vector product. -/
def V3.cross (a b : V3) : V3 :=
  ⟨a.y * b.z - a.z * b.y, a.z * b.x - a.x * b.z, a.x * b.y - a.y * b.x⟩

/-- A triangle mesh: the vertices, and the triangles as three indices of vertices, in the order
that goes counter-clockwise as seen from outside. -/
structure Mesh where
  /-- The vertices. -/
  verts : Array V3
  /-- The triangles. -/
  tris : Array (Nat × Nat × Nat)
  deriving Inhabited

/-- The vertex with the index `i` (the first one, if there is none). -/
def Mesh.v (m : Mesh) (i : Nat) : V3 := m.verts[i]!

/-- The three indices of a triangle are vertices, and are different. -/
def Mesh.valid (m : Mesh) : Bool :=
  m.tris.all fun (a, b, c) =>
    a < m.verts.size && b < m.verts.size && c < m.verts.size && a != b && b != c && a != c

/-- Six times the volume of what the mesh encloses, in cubic micrometres: the sum, over the
triangles, of the scalar triple product of their corners (the divergence theorem). -/
def Mesh.six (m : Mesh) : Int :=
  m.tris.foldl (fun s (a, b, c) => s + (m.v a).dot ((m.v b).cross (m.v c))) 0

/-- The number of an edge from vertex `a` to vertex `b`, for `n` vertices. -/
def edgeKey (n a b : Nat) : Nat := a * n + b

/-- The directed edges of the triangles, as numbers: each triangle goes round its three corners. -/
def Mesh.edges (m : Mesh) : List Nat :=
  m.tris.toList.flatMap fun (a, b, c) =>
    [edgeKey m.verts.size a b, edgeKey m.verts.size b c, edgeKey m.verts.size c a]

/-- The same edges, each reversed. -/
def Mesh.backEdges (m : Mesh) : List Nat :=
  m.tris.toList.flatMap fun (a, b, c) =>
    [edgeKey m.verts.size b a, edgeKey m.verts.size c b, edgeKey m.verts.size a c]

/-- A list of numbers is strictly increasing. -/
def strictAsc : List Nat → Bool
  | a :: b :: l => a < b && strictAsc (b :: l)
  | _ => true

/-- Every directed edge is used once, and its reverse is used too: sort the edges, and the reversed
edges, and compare. -/
def Mesh.closed (m : Mesh) : Bool :=
  let s := m.edges.mergeSort (· ≤ ·)
  strictAsc s && s == m.backEdges.mergeSort (· ≤ ·)

/-- The mould: the direction in which it opens, a point of the plane of parting, and the least sine
of the draft angle as a fraction `sn / sd`. -/
structure Mould where
  /-- The direction of the pull, in any unit (a whole-number vector). -/
  pull : V3
  /-- A point of the plane of parting, in micrometres. -/
  parting : V3
  /-- The numerator of the least sine of the draft angle. -/
  sn : Nat
  /-- The denominator of the least sine of the draft angle. -/
  sd : Nat

/-- The height of a point along the pull direction (times the length of the pull vector). -/
def Mould.h (M : Mould) (p : V3) : Int := M.pull.dot p

/-- The height of the plane of parting. -/
def Mould.h0 (M : Mould) : Int := M.h M.parting

/-- The outward normal of a triangle, as the vector product of two sides (twice its area). -/
def Mesh.normal (m : Mesh) (t : Nat × Nat × Nat) : V3 :=
  ((m.v t.2.1).sub (m.v t.1)).cross ((m.v t.2.2).sub (m.v t.1))

/-- No corner is below the plane of parting. -/
def Mesh.upper (m : Mesh) (M : Mould) (t : Nat × Nat × Nat) : Bool :=
  M.h0 ≤ M.h (m.v t.1) && M.h0 ≤ M.h (m.v t.2.1) && M.h0 ≤ M.h (m.v t.2.2)

/-- No corner is above the plane of parting. -/
def Mesh.lower (m : Mesh) (M : Mould) (t : Nat × Nat × Nat) : Bool :=
  M.h (m.v t.1) ≤ M.h0 && M.h (m.v t.2.1) ≤ M.h0 && M.h (m.v t.2.2) ≤ M.h0

/-- The draft of a triangle: its normal is not zero, and its sine with the pull direction, squared,
is at least `(sn / sd)²`. -/
def Mould.drafted (M : Mould) (n : V3) : Bool :=
  n != ⟨0, 0, 0⟩ &&
    decide (((M.sn : Int) ^ 2) * n.dot n * M.pull.dot M.pull ≤
      ((M.sd : Int) ^ 2) * (n.dot M.pull) ^ 2)

/-- The triangle is in order: in the upper half it faces up, in the lower half it faces down, and
it has the draft. -/
def Mould.triOk (M : Mould) (m : Mesh) (t : Nat × Nat × Nat) : Bool :=
  let n := m.normal t
  M.drafted n &&
    ((m.upper M t && decide (0 ≤ n.dot M.pull)) || (m.lower M t && decide (n.dot M.pull ≤ 0)))

/-- **The check.** The mesh is closed and its volume positive, the pull direction is not zero, the
bound of the draft is a fraction, and every triangle is in order. -/
def checkMould (M : Mould) (m : Mesh) : Bool :=
  m.valid && m.closed && decide (0 < m.six) && decide (0 < M.pull.dot M.pull) &&
    decide (0 < M.sd) && m.tris.all (M.triOk m)

/-- What is wrong, in words, with the first thing that is wrong; `none` if nothing is. Only for
the answer: the proof is `checkMould`. -/
def diagnoseMould (M : Mould) (m : Mesh) : Option String := Id.run do
  if M.pull.dot M.pull == 0 then return some "the pull direction is the zero vector"
  if M.sd == 0 then return some "the denominator of the draft is zero"
  if m.tris.isEmpty then return some "the mesh has no triangle"
  for t in m.tris do
    unless t.1 < m.verts.size && t.2.1 < m.verts.size && t.2.2 < m.verts.size do
      return some s!"a triangle has a vertex that is not in the list ({t.1}, {t.2.1}, {t.2.2})"
    if t.1 == t.2.1 || t.2.1 == t.2.2 || t.1 == t.2.2 then
      return some s!"the triangle {t.1}, {t.2.1}, {t.2.2} repeats a vertex"
  unless m.closed do
    return some "the mesh is not a closed oriented surface: some edge is not used once in each \
      sense (a hole, an edge shared by more than two triangles, or triangles of opposite order)"
  unless 0 < m.six do
    return some "the volume is not positive: the triangles go clockwise as seen from outside"
  let mut i := 0
  for t in m.tris do
    unless M.triOk m t do
      let n := m.normal t
      let nd := n.dot M.pull
      let why :=
        if !(M.drafted n) && n == ⟨0, 0, 0⟩ then "has no area"
        else if !(m.upper M t) && !(m.lower M t) then "crosses the plane of parting"
        else if !M.drafted n then "is tilted from the pull direction by less than the draft"
        else if m.upper M t && nd < 0 then
          "is above the plane of parting but faces down: an undercut"
        else "is below the plane of parting but faces up: an undercut"
      let bad := (m.tris.filter fun u => !(M.triOk m u)).size
      let more := if bad > 1 then s!"; {bad - 1} more triangles are not in order" else ""
      return some s!"triangle {i} ({t.1}, {t.2.1}, {t.2.2}) {why}{more}"
    i := i + 1
  return none

end Englib.Manufacturing.Mold
