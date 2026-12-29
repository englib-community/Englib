/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Manufacturing.MoldPart
public import Englib.Manufacturing.Mold
public import Englib.Manufacturing.Mold.Surface

/-!
# Moulded part certificates: what a verified one means

## Main statements

* `Cert.VerifiedMoldPart.safe`: the mesh is closed and oriented, and every face is in order.
* `Cert.VerifiedMoldPart.no_pinch`, `no_crossing`, `wall`: what the optional checks say, when asked.
-/

@[expose] public section

open Englib.Manufacturing.Mold

namespace Englib.Cert

/-- **A verified `mold-part` certificate**: the mesh is a closed oriented surface of positive
volume; the pull direction is not zero; every triangle is in the upper half of the part, with an
outward normal making an acute (or right) angle with the pull direction, or in the lower half with
an obtuse (or right) angle; and the square of the sine of the angle between its plane and the
pull direction is at least the square of the stated bound. That the mesh does not cross itself, has
no pinched vertex and keeps a wall is not said here: see the theorems below, which hold only if it
was asked. -/
theorem VerifiedMoldPart.safe (V : VerifiedMoldPart) :
    V.mesh.Closed ∧ 0 < V.mesh.six ∧ 0 < V.M.pull.dot V.M.pull ∧
    ∀ t ∈ V.mesh.tris, V.M.Right V.mesh t ∧
      ((V.M.sn : ℝ) / V.M.sd) ^ 2 ≤
        (((V.mesh.normal t).dot V.M.pull : Int) : ℝ) ^ 2 /
          ((((V.mesh.normal t).dot (V.mesh.normal t) : Int) : ℝ) *
            ((V.M.pull.dot V.M.pull : Int) : ℝ)) := by
  obtain ⟨hc, hv, hd, hsd, ht⟩ := checkMould_sound V.ok
  exact ⟨hc, hv, hd, fun t htm => ⟨ht t htm, (ht t htm).sin_sq hd hsd⟩⟩

/-- **No pinched vertex**, if it was asked: for every vertex that has an edge, one edge `v → b0`
leads to every other edge `v → w` that leaves `v`, by going from triangle to triangle round `v`. So
the triangles that meet at a vertex form one ring (the surface is a manifold there). -/
theorem VerifiedMoldPart.no_pinch (V : VerifiedMoldPart) (h : V.noPinch = true) :
    V.mesh.Fans :=
  Mesh.fansOk_sound (V.pinchOk h)

/-- **No two triangles cross**, if it was asked: two triangles of the mesh that have no corner in
common (as numbers of vertices) have no point in common (the points are those of the closed
triangles, in micrometres). Two triangles that share a corner are not compared. -/
theorem VerifiedMoldPart.no_crossing (V : VerifiedMoldPart) (h : V.noCrossing = true) {i j : Nat}
    (hij : i < j) (hj : j < V.mesh.tris.size)
    (hs : sharesVertex V.mesh.tris[i]! V.mesh.tris[j]! = false) {x y : ℝ × ℝ × ℝ}
    (hx : InTri (V.mesh.tri3 V.mesh.tris[i]!) x) (hy : InTri (V.mesh.tri3 V.mesh.tris[j]!) y) :
    x ≠ y :=
  Mesh.noCross_sound (V.crossOk h) hij hj hs hx hy

/-- **A wall**, if it was asked, of `V.wall` micrometres: from the centre of the `i`-th triangle,
the points `centre − s n` (`n` the normal vector of the triangle, see `Tri3.wallPoint`), for every
`s ≥ 0` such that the point is at most the wall away from the centre (`s² |n|² ≤ wall²`), are on
no other triangle of the mesh. This is a test along one segment of each triangle, not a proof
that the wall is thick everywhere. -/
theorem VerifiedMoldPart.wall_kept (V : VerifiedMoldPart) (h : 0 < V.wall) {i j : Nat}
    (hi : i < V.mesh.tris.size) (hj : j < V.mesh.tris.size) (hne : i ≠ j) {s : ℝ} (hs0 : 0 ≤ s)
    (hs : s ^ 2 * (((V.mesh.tri3 V.mesh.tris[i]!).normal.dot
      (V.mesh.tri3 V.mesh.tris[i]!).normal : Int) : ℝ) ≤ (V.wall : ℝ) ^ 2) {y : ℝ × ℝ × ℝ}
    (hy : InTri (V.mesh.tri3 V.mesh.tris[j]!) y) :
    y ≠ (V.mesh.tri3 V.mesh.tris[i]!).wallPoint s :=
  Mesh.wallOk_sound (V.wallOk h) hi hj hne hs0 hs hy

end Englib.Cert
