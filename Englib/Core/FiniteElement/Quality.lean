/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.FiniteElement.Quality.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Tactic.Linarith
public import Englib.Core.Parallel

/-!
# Mesh quality: positive Jacobians, angles and edge lengths

A finite element program maps each element of its mesh from a reference shape. If that map
folds (its Jacobian determinant is zero or negative somewhere), the element is inverted and the
results are meaningless; elements with very small or very large angles make the results less
accurate and the equations harder to solve. Mesh generators and solvers check this in floating
point. This module states the checks with exact fractions, for meshes whose corners are given
as fractions (for instance the exact values of the binary64 coordinates).

* **Triangles and tetrahedra** have an affine map whose Jacobian determinant is the constant
  `jacs`: twice the area, or six times the volume, positive when the corners are in the stated
  order.
* **Quadrilaterals** have a bilinear map. Its Jacobian determinant at a point of the unit
  square is the bilinear interpolation of its values at the four corners (`quadJac_eq`), so it is
  positive everywhere as soon as it is at the corners (`quadJac_pos`).
* **Angles** are bounded through their cosines, compared exactly by squaring (`cosLe_sound`,
  `cosGe_sound`): no square root is computed. For a tetrahedron the angles are the dihedral
  angles at its six edges, the angles between the normals of the two faces there; by Lagrange's
  identity (`vdot_cross3`) that is the angle between the two faces' directions away from the
  edge.

Not checked here: that the elements cover the intended region without overlap
(`Englib.Core.FiniteElement.TriCover` does it for triangles), or that the mesh is fine enough
for some accuracy (error estimates, such as `tri-error`, do).

## Main statements

* `quadJac_eq`, `quadJac_pos`: the Jacobian of a bilinear quadrilateral is positive on the whole
  square when it is at the corners; `quadMap_derivX`, `quadMap_derivY`: `quadJac` is the
  Jacobian determinant of the map.
* `cosLe_sound`, `cosGe_sound`: the exact tests of cosines.
* `vdot_cross3`: Lagrange's identity, `(u × v) · (u × w) = |u|² (v · w) − (u · v)(u · w)`.

## Summary

- Contents: mesh quality: positive Jacobians of triangles, bilinear quadrilaterals and
  tetrahedra, bounds on angles (dihedral angles in space) and edge lengths
- Results: **a bilinear quadrilateral whose Jacobian is positive at its corners has a positive
  Jacobian everywhere**; exact cosine tests without square roots

## Field

400999 (Engineering not elsewhere classified)
-/

@[expose] public section

namespace Englib

namespace MeshQuality

/-- A vector's dot product with itself is not negative. -/
theorem vdot_self_nonneg (u : List ℚ) : 0 ≤ vdot u u := by
  unfold vdot
  induction u with
  | nil => simp
  | cons a t ih => simpa using add_nonneg (mul_self_nonneg a) ih

/-- The angle test over fractions: `u · v ≤ c |u| |v|` written with squares, as `cosLe` tests
it in integers. -/
def CosLeQ (u v : List ℚ) (c : ℚ) : Prop :=
  if 0 ≤ c then vdot u v ≤ 0 ∨ vdot u v * vdot u v ≤ c * c * (vdot u u * vdot v v)
  else vdot u v < 0 ∧ c * c * (vdot u u * vdot v v) ≤ vdot u v * vdot u v

/-- The angle test over fractions: `u · v ≥ c |u| |v|` written with squares. -/
def CosGeQ (u v : List ℚ) (c : ℚ) : Prop :=
  if c ≤ 0 then 0 ≤ vdot u v ∨ vdot u v * vdot u v ≤ c * c * (vdot u u * vdot v v)
  else 0 < vdot u v ∧ c * c * (vdot u u * vdot v v) ≤ vdot u v * vdot u v

/-- **The test `CosLeQ` is sound**: `u · v ≤ c |u| |v|`, so the angle between `u` and `v` is
at least `arccos c` (if neither is zero). -/
theorem cosLeQ_sound (u v : List ℚ) (c : ℚ) (h : CosLeQ u v c) :
    ((vdot u v : ℚ) : ℝ) ≤ c * (√((vdot u u : ℚ) : ℝ) * √((vdot v v : ℚ) : ℝ)) := by
  have hu : (0 : ℝ) ≤ vdot u u := by exact_mod_cast vdot_self_nonneg u
  have hv : (0 : ℝ) ≤ vdot v v := by exact_mod_cast vdot_self_nonneg v
  set s : ℝ := √((vdot u u : ℚ) : ℝ) * √((vdot v v : ℚ) : ℝ) with hs
  have s0 : 0 ≤ s := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have ss : s * s = ((vdot u u : ℚ) : ℝ) * vdot v v := by
    rw [hs, mul_mul_mul_comm, Real.mul_self_sqrt hu, Real.mul_self_sqrt hv]
  unfold CosLeQ at h
  split_ifs at h with hc
  · have hc' : (0 : ℝ) ≤ c := by exact_mod_cast hc
    rcases h with h | h
    · have : ((vdot u v : ℚ) : ℝ) ≤ 0 := by exact_mod_cast h
      nlinarith [mul_nonneg hc' s0]
    · have h' : ((vdot u v : ℚ) : ℝ) * vdot u v ≤ c * c * (vdot u u * vdot v v) := by
        exact_mod_cast h
      rw [← ss] at h'
      by_contra hlt
      have := mul_lt_mul'' (not_le.mp hlt) (not_le.mp hlt) (mul_nonneg hc' s0)
        (mul_nonneg hc' s0)
      nlinarith
  · have hc' : (c : ℝ) < 0 := by exact_mod_cast lt_of_not_ge hc
    have h1' : ((vdot u v : ℚ) : ℝ) < 0 := by exact_mod_cast h.1
    have h2' : (c : ℝ) * c * (vdot u u * vdot v v) ≤ vdot u v * vdot u v := by
      exact_mod_cast h.2
    rw [← ss] at h2'
    nlinarith [mul_nonneg (neg_nonneg.mpr hc'.le) s0]

/-- **The test `CosGeQ` is sound**: `u · v ≥ c |u| |v|`, so the angle between `u` and `v` is
at most `arccos c` (if neither is zero). -/
theorem cosGeQ_sound (u v : List ℚ) (c : ℚ) (h : CosGeQ u v c) :
    c * (√((vdot u u : ℚ) : ℝ) * √((vdot v v : ℚ) : ℝ)) ≤ vdot u v := by
  have hu : (0 : ℝ) ≤ vdot u u := by exact_mod_cast vdot_self_nonneg u
  have hv : (0 : ℝ) ≤ vdot v v := by exact_mod_cast vdot_self_nonneg v
  set s : ℝ := √((vdot u u : ℚ) : ℝ) * √((vdot v v : ℚ) : ℝ) with hs
  have s0 : 0 ≤ s := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have ss : s * s = ((vdot u u : ℚ) : ℝ) * vdot v v := by
    rw [hs, mul_mul_mul_comm, Real.mul_self_sqrt hu, Real.mul_self_sqrt hv]
  unfold CosGeQ at h
  split_ifs at h with hc
  · have hc' : (c : ℝ) ≤ 0 := by exact_mod_cast hc
    rcases h with h | h
    · have : (0 : ℝ) ≤ vdot u v := by exact_mod_cast h
      nlinarith [mul_nonneg (neg_nonneg.mpr hc') s0]
    · have h' : ((vdot u v : ℚ) : ℝ) * vdot u v ≤ c * c * (vdot u u * vdot v v) := by
        exact_mod_cast h
      rw [← ss] at h'
      nlinarith [mul_nonneg (neg_nonneg.mpr hc') s0]
  · have hc' : (0 : ℝ) < c := by exact_mod_cast lt_of_not_ge hc
    have h1' : (0 : ℝ) < vdot u v := by exact_mod_cast h.1
    have h2' : (c : ℝ) * c * (vdot u u * vdot v v) ≤ vdot u v * vdot u v := by
      exact_mod_cast h.2
    rw [← ss] at h2'
    nlinarith [mul_nonneg hc'.le s0]

/-! ### Casts and scaling

The geometry commutes with ring maps (from integers to fractions) and scales with the corners. -/

section Ring

variable {α β : Type} [CommRing α] [CommRing β]

/-- A vector times `a`. -/
def sc (a : α) (u : List α) : List α := u.map (a * ·)

/-- A coordinate through a ring map. -/
theorem co_map (f : α →+* β) (p : List α) (j : ℕ) : co (p.map f) j = f (co p j) := by
  simp only [co, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases p[j]? <;> simp

/-- A corner through a ring map. -/
theorem pt_map (f : α →+* β) (P : List (List α)) (i : ℕ) :
    pt (P.map (·.map f)) i = (pt P i).map f := by
  simp only [pt, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases P[i]? <;> simp

/-- A difference through a ring map. -/
theorem vsub_map (f : α →+* β) (n : ℕ) (p q : List α) :
    vsub n (p.map f) (q.map f) = (vsub n p q).map f := by
  simp [vsub, co_map, map_sub]

/-- A dot product through a ring map. -/
theorem vdot_map (f : α →+* β) (u v : List α) : vdot (u.map f) (v.map f) = f (vdot u v) := by
  induction u generalizing v with
  | nil => simp [vdot]
  | cons a t ih =>
    cases v with
    | nil => simp [vdot]
    | cons b w => simpa [vdot, List.zipWith_cons_cons, map_add, map_mul] using ih w

/-- A plane cross product through a ring map. -/
theorem cross2_map (f : α →+* β) (u v : List α) :
    cross2 (u.map f) (v.map f) = f (cross2 u v) := by
  simp [cross2, co_map, map_sub, map_mul]

/-- A cross product through a ring map. -/
theorem cross3_map (f : α →+* β) (u v : List α) :
    cross3 (u.map f) (v.map f) = (cross3 u v).map f := by
  simp [cross3, co_map, map_sub, map_mul]

/-- The Jacobians through a ring map. -/
theorem jacs_map (f : α →+* β) (s : Shape) (P : List (List α)) :
    jacs s (P.map (·.map f)) = (jacs s P).map f := by
  cases s <;> simp [jacs, pt_map, vsub_map, cross2_map, cross3_map, vdot_map]

/-- The angle pairs through a ring map. -/
theorem anglePairs_map (f : α →+* β) (s : Shape) (P : List (List α)) :
    anglePairs s (P.map (·.map f)) = (anglePairs s P).map fun p => (p.1.map f, p.2.map f) := by
  cases s <;> simp [anglePairs, pt_map, vsub_map, cross3_map, tetEdges]

/-- The edges through a ring map. -/
theorem edgeVecs_map (f : α →+* β) (s : Shape) (P : List (List α)) :
    edgeVecs s (P.map (·.map f)) = (edgeVecs s P).map (·.map f) := by
  cases s <;> simp [edgeVecs, pt_map, vsub_map, tetEdges]

/-- A coordinate of a scaled vector. -/
theorem co_sc (a : α) (p : List α) (j : ℕ) : co (sc a p) j = a * co p j := by
  simp only [co, sc, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases p[j]? <;> simp

/-- A corner of scaled corners. -/
theorem pt_sc (a : α) (P : List (List α)) (i : ℕ) : pt (P.map (sc a)) i = sc a (pt P i) := by
  simp only [pt, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases P[i]? <;> simp [sc]

/-- The difference of scaled points. -/
theorem vsub_sc (a : α) (n : ℕ) (p q : List α) : vsub n (sc a p) (sc a q) = sc a (vsub n p q) := by
  simp only [vsub, co_sc]
  simp only [sc, List.map_map, Function.comp_def, mul_sub]

/-- The dot product of scaled vectors. -/
theorem vdot_sc (a b : α) (u v : List α) : vdot (sc a u) (sc b v) = a * b * vdot u v := by
  induction u generalizing v with
  | nil => simp [vdot, sc]
  | cons x t ih =>
    cases v with
    | nil => simp [vdot, sc]
    | cons y w =>
      have := ih w
      simp only [vdot, sc, List.map_cons, List.zipWith_cons_cons, List.sum_cons] at this ⊢
      rw [this]; ring

/-- The plane cross product of scaled vectors. -/
theorem cross2_sc (a b : α) (u v : List α) : cross2 (sc a u) (sc b v) = a * b * cross2 u v := by
  simp only [cross2, co_sc]; ring

/-- The cross product of scaled vectors. -/
theorem cross3_sc (a b : α) (u v : List α) :
    cross3 (sc a u) (sc b v) = sc (a * b) (cross3 u v) := by
  simp only [cross3, co_sc]
  simp only [sc, List.map_cons, List.map_nil, List.cons.injEq, and_true]
  refine ⟨by ring, by ring, by ring⟩

/-- The power of the scale in a Jacobian: 2 in the plane, 3 in space. -/
def jexp : Shape → ℕ
  | .tet => 3
  | _ => 2

/-- The power of the scale in an angle pair: 1 in the plane, 2 in space (normals). -/
def pexp : Shape → ℕ
  | .tet => 2
  | _ => 1

/-- The Jacobians of scaled corners. -/
theorem jacs_sc (a : α) (s : Shape) (P : List (List α)) :
    jacs s (P.map (sc a)) = (jacs s P).map (a ^ jexp s * ·) := by
  cases s
  · simp only [jacs, jexp, pt_sc, vsub_sc, cross2_sc, List.map_cons, List.map_nil,
      List.cons.injEq, and_true]
    ring
  · simp only [jacs, jexp, pt_sc, vsub_sc, cross2_sc, List.map_map]
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp_apply]
    ring
  · simp only [jacs, jexp, pt_sc, vsub_sc, cross3_sc, vdot_sc, List.map_cons, List.map_nil,
      List.cons.injEq, and_true]
    ring

/-- The angle pairs of scaled corners. -/
theorem anglePairs_sc (a : α) (s : Shape) (P : List (List α)) :
    anglePairs s (P.map (sc a)) =
      (anglePairs s P).map fun p => (sc (a ^ pexp s) p.1, sc (a ^ pexp s) p.2) := by
  cases s <;> simp [anglePairs, pexp, pt_sc, vsub_sc, cross3_sc, tetEdges, sq]

/-- The edges of scaled corners. -/
theorem edgeVecs_sc (a : α) (s : Shape) (P : List (List α)) :
    edgeVecs s (P.map (sc a)) = (edgeVecs s P).map (sc a) := by
  cases s <;> simp [edgeVecs, pt_sc, vsub_sc, tetEdges]

end Ring

/-- The dot product of the first three coordinates. -/
def dot3 (u v : List ℚ) : ℚ := co u 0 * co v 0 + co u 1 * co v 1 + co u 2 * co v 2

/-- **Lagrange's identity**: `(u × v) · (u × w) = |u|² (v · w) − (u · v)(u · w)`. With `u`
along an edge, it is `|u|²` times the dot product of the parts of `v` and `w` across the edge,
so the angle between the two face normals is the dihedral angle. -/
theorem vdot_cross3 (u v w : List ℚ) :
    vdot (cross3 u v) (cross3 u w) = dot3 u u * dot3 v w - dot3 u v * dot3 u w := by
  simp only [vdot, cross3, dot3, List.zipWith_cons_cons, List.zipWith_nil_left, List.sum_cons,
    List.sum_nil]
  ring

/-- Coordinate `j` of corner `i`, as a real number. -/
noncomputable def cr (P : List (List ℚ)) (i j : ℕ) : ℝ := ((co (pt P i) j : ℚ) : ℝ)

/-- The bilinear map of a quadrilateral, coordinate `j`: the point at `(ξ, η)` of the unit
square, `Σ Nᵢ(ξ, η) pᵢ` with `N₀ = (1 − ξ)(1 − η)`, `N₁ = ξ (1 − η)`, `N₂ = ξ η`,
`N₃ = (1 − ξ) η`, so corners `0, 1, 2, 3` are the images of `(0, 0), (1, 0), (1, 1), (0, 1)`. -/
noncomputable def quadMap (P : List (List ℚ)) (j : ℕ) (ξ η : ℝ) : ℝ :=
  (1 - ξ) * (1 - η) * cr P 0 j + ξ * (1 - η) * cr P 1 j + ξ * η * cr P 2 j +
    (1 - ξ) * η * cr P 3 j

/-- Its derivative along `ξ`. -/
noncomputable def dξ (P : List (List ℚ)) (j : ℕ) (η : ℝ) : ℝ :=
  (1 - η) * (cr P 1 j - cr P 0 j) + η * (cr P 2 j - cr P 3 j)

/-- Its derivative along `η`. -/
noncomputable def dη (P : List (List ℚ)) (j : ℕ) (ξ : ℝ) : ℝ :=
  (1 - ξ) * (cr P 3 j - cr P 0 j) + ξ * (cr P 2 j - cr P 1 j)

/-- An affine function `a + t b` has the derivative `b`. -/
theorem hasDerivAt_affine (a b t : ℝ) : HasDerivAt (fun t => a + t * b) b t := by
  have h := ((hasDerivAt_id t).mul_const b).const_add a
  simp only [id, one_mul] at h
  exact h

/-- `dξ` is the derivative of the map along `ξ`. -/
theorem quadMap_derivX (P : List (List ℚ)) (j : ℕ) (ξ η : ℝ) :
    HasDerivAt (fun ξ => quadMap P j ξ η) (dξ P j η) ξ := by
  have e : (fun ξ => quadMap P j ξ η) =
      fun ξ => ((1 - η) * cr P 0 j + η * cr P 3 j) + ξ * dξ P j η := by
    funext ξ; simp only [quadMap, dξ]; ring
  rw [e]; exact hasDerivAt_affine _ _ ξ

/-- `dη` is the derivative of the map along `η`. -/
theorem quadMap_derivY (P : List (List ℚ)) (j : ℕ) (ξ η : ℝ) :
    HasDerivAt (fun η => quadMap P j ξ η) (dη P j ξ) η := by
  have e : (fun η => quadMap P j ξ η) =
      fun η => ((1 - ξ) * cr P 0 j + ξ * cr P 1 j) + η * dη P j ξ := by
    funext η; simp only [quadMap, dη]; ring
  rw [e]; exact hasDerivAt_affine _ _ η

/-- The Jacobian determinant of the bilinear map of a quadrilateral at `(ξ, η)`:
`∂x/∂ξ ∂y/∂η − ∂y/∂ξ ∂x/∂η`. -/
noncomputable def quadJac (P : List (List ℚ)) (ξ η : ℝ) : ℝ :=
  dξ P 0 η * dη P 1 ξ - dξ P 1 η * dη P 0 ξ

/-- The Jacobian at corner `i`, as `jacs` computes it. -/
noncomputable def cornerJac (P : List (List ℚ)) (i : ℕ) : ℝ :=
  ((cross2 (vsub 2 (pt P ((i + 1) % 4)) (pt P i)) (vsub 2 (pt P ((i + 3) % 4)) (pt P i)) : ℚ) : ℝ)

/-- The corner Jacobian written out with the coordinates of the corners. -/
theorem cornerJac_eq (P : List (List ℚ)) (i : ℕ) :
    cornerJac P i = ((cr P ((i + 1) % 4) 0 - cr P i 0) * (cr P ((i + 3) % 4) 1 - cr P i 1) -
      (cr P ((i + 1) % 4) 1 - cr P i 1) * (cr P ((i + 3) % 4) 0 - cr P i 0)) := by
  simp [cornerJac, cross2, vsub, co, cr, List.range_succ]

/-- **The Jacobian of a bilinear quadrilateral is the bilinear interpolation of its values at
the corners** (its `ξ η` terms cancel). -/
theorem quadJac_eq (P : List (List ℚ)) (ξ η : ℝ) :
    quadJac P ξ η = (1 - ξ) * (1 - η) * cornerJac P 0 + ξ * (1 - η) * cornerJac P 1 +
      ξ * η * cornerJac P 2 + (1 - ξ) * η * cornerJac P 3 := by
  rw [cornerJac_eq P 0, cornerJac_eq P 1, cornerJac_eq P 2,
    cornerJac_eq P 3]
  simp only [quadJac, dξ, dη, Nat.reduceAdd, Nat.reduceMod]
  ring

/-- **Positive at the corners, positive everywhere**: if the checker found the four corner
Jacobians of a quadrilateral positive, its bilinear map has a positive Jacobian determinant at
every point of the unit square, so it does not fold. -/
theorem quadJac_pos (P : List (List ℚ)) (h : ∀ J ∈ jacs .quad P, 0 < J) (ξ η : ℝ)
    (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) : 0 < quadJac P ξ η := by
  have hc : ∀ i < 4, 0 < cornerJac P i := by
    intro i hi
    have := h _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
    unfold cornerJac
    exact_mod_cast this
  rw [quadJac_eq]
  have h0 := hc 0 (by omega); have h1 := hc 1 (by omega)
  have h2 := hc 2 (by omega); have h3 := hc 3 (by omega)
  set m := min (min (cornerJac P 0) (cornerJac P 1)) (min (cornerJac P 2) (cornerJac P 3))
  have hm : 0 < m := lt_min (lt_min h0 h1) (lt_min h2 h3)
  have a0 : m ≤ cornerJac P 0 := le_trans (min_le_left _ _) (min_le_left _ _)
  have a1 : m ≤ cornerJac P 1 := le_trans (min_le_left _ _) (min_le_right _ _)
  have a2 : m ≤ cornerJac P 2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have a3 : m ≤ cornerJac P 3 := le_trans (min_le_right _ _) (min_le_right _ _)
  have w0 : 0 ≤ (1 - ξ) * (1 - η) := mul_nonneg (by linarith) (by linarith)
  have w1 : 0 ≤ ξ * (1 - η) := mul_nonneg hξ0 (by linarith)
  have w2 : 0 ≤ ξ * η := mul_nonneg hξ0 hη0
  have w3 : 0 ≤ (1 - ξ) * η := mul_nonneg (by linarith) hη0
  nlinarith [mul_le_mul_of_nonneg_left a0 w0, mul_le_mul_of_nonneg_left a1 w1,
    mul_le_mul_of_nonneg_left a2 w2, mul_le_mul_of_nonneg_left a3 w3]

/-- An element of a mesh that passed `meshOk` passed `elemOk`. -/
theorem meshOk_elem {s : Shape} {C : Claims} {N : Array (List ℚ)} {E : List (List ℕ)}
    (h : meshOk s C N E = true) {e : List ℕ} (he : e ∈ E) : elemOk s C (corners N e) = true := by
  unfold meshOk at h
  rw [Par.all_eq] at h
  exact List.all_eq_true.mp h e he

/-! ### From the integer tests to the fractions -/

/-- The common denominator of an element is positive and a multiple of every denominator. -/
theorem denOf_spec (P : List (List ℚ)) :
    0 < denOf P ∧ ∀ p ∈ P, ∀ x ∈ p, x.den ∣ denOf P := by
  have inner : ∀ (p : List ℚ) (a : ℕ), 0 < a →
      0 < p.foldl (fun a x => Nat.lcm a x.den) a ∧ a ∣ p.foldl (fun a x => Nat.lcm a x.den) a ∧
        ∀ x ∈ p, x.den ∣ p.foldl (fun a x => Nat.lcm a x.den) a := by
    intro p
    induction p with
    | nil => intro a ha; simp [ha]
    | cons y t ih =>
      intro a ha
      have hl : 0 < Nat.lcm a y.den := Nat.lcm_pos ha y.den_pos
      obtain ⟨h1, h2, h3⟩ := ih _ hl
      refine ⟨h1, (Nat.dvd_lcm_left a y.den).trans h2, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact (Nat.dvd_lcm_right a x.den).trans h2
      · exact h3 x hx
  have outer : ∀ (P : List (List ℚ)) (a : ℕ), 0 < a →
      0 < P.foldl (fun a p => p.foldl (fun a x => Nat.lcm a x.den) a) a ∧
        ∀ p ∈ P, ∀ x ∈ p, x.den ∣ P.foldl (fun a p => p.foldl (fun a x => Nat.lcm a x.den) a) a
      := by
    intro P
    induction P with
    | nil => intro a ha; simp [ha]
    | cons p t ih =>
      intro a ha
      obtain ⟨g1, _, g3⟩ := inner p a ha
      obtain ⟨h1, h3⟩ := ih _ g1
      refine ⟨h1, ?_⟩
      intro q hq x hx
      rcases List.mem_cons.mp hq with rfl | hq
      · -- the later folds keep multiples
        have keep : ∀ (Q : List (List ℚ)) (b : ℕ), 0 < b →
            b ∣ Q.foldl (fun a p => p.foldl (fun a x => Nat.lcm a x.den) a) b := by
          intro Q
          induction Q with
          | nil => intro b _; simp
          | cons r u ihu =>
            intro b hb
            obtain ⟨k1, k2, _⟩ := inner r b hb
            exact k2.trans (ihu _ k1)
        exact (g3 x hx).trans (keep t _ g1)
      · exact h3 q hq x hx
  exact outer P 1 Nat.one_pos

/-- The integer corners, as fractions, are the corners times the common denominator. -/
theorem scaleInt_cast (P : List (List ℚ)) :
    (scaleInt (denOf P) P).map (·.map (Int.castRingHom ℚ)) = P.map (sc (denOf P : ℚ)) := by
  obtain ⟨_, hd⟩ := denOf_spec P
  simp only [scaleInt, List.map_map]
  refine List.map_congr_left fun p hp => ?_
  simp only [Function.comp_apply, List.map_map, sc]
  refine List.map_congr_left fun x hx => ?_
  obtain ⟨k, hk⟩ := hd p hp x hx
  simp only [Function.comp_apply, eq_intCast, Int.cast_mul, Int.cast_natCast]
  have hk' : denOf P / x.den = k := by
    rw [hk, Nat.mul_div_cancel_left _ x.den_pos]
  rw [hk', hk]
  push_cast
  rw [← Rat.mul_den_eq_num x]
  ring

/-- The integer test `cosLe` is the test over fractions `CosLeQ`. -/
theorem cosLe_cast (u v : List ℤ) (c : ℚ) (h : cosLe u v c = true) :
    CosLeQ (u.map (Int.castRingHom ℚ)) (v.map (Int.castRingHom ℚ)) c := by
  rw [CosLeQ, vdot_map, vdot_map, vdot_map]
  simp only [eq_intCast]
  have hq : (0 : ℚ) < c.den := by exact_mod_cast c.den_pos
  have hc : c = c.num / c.den := (Rat.num_div_den c).symm
  unfold cosLe at h
  by_cases hn : 0 ≤ c.num
  · simp only [hn, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq] at h
    have hc0 : 0 ≤ c := Rat.num_nonneg.mp hn
    simp only [hc0, ↓reduceIte]
    rcases h with h | h
    · left; exact_mod_cast h
    · right
      have h' : ((vdot u v * vdot u v * (c.den * c.den) : ℤ) : ℚ) ≤
          ((c.num * c.num * (vdot u u * vdot v v) : ℤ) : ℚ) := by exact_mod_cast h
      push_cast at h'
      rw [hc]
      rw [div_mul_div_comm, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      linarith
  · simp only [hn, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h
    have hc0 : ¬ 0 ≤ c := fun h0 => hn (Rat.num_nonneg.mpr h0)
    simp only [hc0, ↓reduceIte]
    refine ⟨by exact_mod_cast h.1, ?_⟩
    have h' : ((c.num * c.num * (vdot u u * vdot v v) : ℤ) : ℚ) ≤
        ((vdot u v * vdot u v * (c.den * c.den) : ℤ) : ℚ) := by exact_mod_cast h.2
    push_cast at h'
    rw [hc]
    rw [div_mul_div_comm, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith

/-- The integer test `cosGe` is the test over fractions `CosGeQ`. -/
theorem cosGe_cast (u v : List ℤ) (c : ℚ) (h : cosGe u v c = true) :
    CosGeQ (u.map (Int.castRingHom ℚ)) (v.map (Int.castRingHom ℚ)) c := by
  rw [CosGeQ, vdot_map, vdot_map, vdot_map]
  simp only [eq_intCast]
  have hq : (0 : ℚ) < c.den := by exact_mod_cast c.den_pos
  have hc : c = c.num / c.den := (Rat.num_div_den c).symm
  unfold cosGe at h
  by_cases hn : c.num ≤ 0
  · simp only [hn, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq] at h
    have hc0 : c ≤ 0 := Rat.num_nonpos.mp hn
    simp only [hc0, ↓reduceIte]
    rcases h with h | h
    · left; exact_mod_cast h
    · right
      have h' : ((vdot u v * vdot u v * (c.den * c.den) : ℤ) : ℚ) ≤
          ((c.num * c.num * (vdot u u * vdot v v) : ℤ) : ℚ) := by exact_mod_cast h
      push_cast at h'
      rw [hc]
      rw [div_mul_div_comm, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      linarith
  · simp only [hn, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h
    have hc0 : ¬ c ≤ 0 := fun h0 => hn (Rat.num_nonpos.mpr h0)
    simp only [hc0, ↓reduceIte]
    refine ⟨by exact_mod_cast h.1, ?_⟩
    have h' : ((c.num * c.num * (vdot u u * vdot v v) : ℤ) : ℚ) ≤
        ((vdot u v * vdot u v * (c.den * c.den) : ℤ) : ℚ) := by exact_mod_cast h.2
    push_cast at h'
    rw [hc]
    rw [div_mul_div_comm, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith

/-- The angle tests do not change when both vectors are scaled by the same positive number. -/
theorem cosLeQ_sc {a : ℚ} (ha : 0 < a) {u v : List ℚ} {c : ℚ} (h : CosLeQ (sc a u) (sc a v) c) :
    CosLeQ u v c := by
  have a2 : 0 < a * a := mul_pos ha ha
  have a4 : 0 < a * a * (a * a) := mul_pos a2 a2
  unfold CosLeQ at h ⊢
  simp only [vdot_sc] at h
  split_ifs at h ⊢
  · rcases h with h | h
    · left; exact nonpos_of_mul_nonpos_right (by linarith) a2
    · right
      have : a * a * (a * a) * (vdot u v * vdot u v) ≤
          a * a * (a * a) * (c * c * (vdot u u * vdot v v)) := by linarith
      exact le_of_mul_le_mul_left this a4
  · refine ⟨?_, ?_⟩
    · have := h.1; nlinarith
    · have : a * a * (a * a) * (c * c * (vdot u u * vdot v v)) ≤
          a * a * (a * a) * (vdot u v * vdot u v) := by linarith [h.2]
      exact le_of_mul_le_mul_left this a4

/-- The same for `CosGeQ`. -/
theorem cosGeQ_sc {a : ℚ} (ha : 0 < a) {u v : List ℚ} {c : ℚ} (h : CosGeQ (sc a u) (sc a v) c) :
    CosGeQ u v c := by
  have a2 : 0 < a * a := mul_pos ha ha
  have a4 : 0 < a * a * (a * a) := mul_pos a2 a2
  unfold CosGeQ at h ⊢
  simp only [vdot_sc] at h
  split_ifs at h ⊢
  · rcases h with h | h
    · left; exact nonneg_of_mul_nonneg_right (by linarith) a2
    · right
      have : a * a * (a * a) * (vdot u v * vdot u v) ≤
          a * a * (a * a) * (c * c * (vdot u u * vdot v v)) := by linarith
      exact le_of_mul_le_mul_left this a4
  · refine ⟨?_, ?_⟩
    · have := h.1; nlinarith
    · have : a * a * (a * a) * (c * c * (vdot u u * vdot v v)) ≤
          a * a * (a * a) * (vdot u v * vdot u v) := by linarith [h.2]
      exact le_of_mul_le_mul_left this a4

/-- The parts of the test of one element. -/
theorem elemOk_parts {s : Shape} {C : Claims} {P : List (List ℚ)} (h : elemOk s C P = true) :
    (jacs s (scaleInt (denOf P) P)).all (0 < ·) = true ∧
      (∀ c, C.minCos = some c →
        (anglePairs s (scaleInt (denOf P) P)).all (fun p => cosLe p.1 p.2 c) = true) ∧
      (∀ c, C.maxCos = some c →
        (anglePairs s (scaleInt (denOf P) P)).all (fun p => cosGe p.1 p.2 c) = true) ∧
      (∀ hh, C.maxEdge2 = some hh → (edgeVecs s (scaleInt (denOf P) P)).all (fun e =>
        decide (vdot e e * (hh.den : ℤ) ≤ hh.num * ((denOf P * denOf P : ℕ) : ℤ))) = true) := by
  simp only [elemOk, elemOkI, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨h1, fun c hc => ?_, fun c hc => ?_, fun e he => ?_⟩
  · simpa [hc] using h2
  · simpa [hc] using h3
  · simpa [he] using h4

/-- An element that passed: its Jacobian determinants are positive. -/
theorem elemOk_jac {s : Shape} {C : Claims} {P : List (List ℚ)} (h : elemOk s C P = true) :
    ∀ J ∈ jacs s P, 0 < J := by
  intro J hJ
  have hD : (0 : ℚ) < denOf P := by exact_mod_cast (denOf_spec P).1
  have hm : (denOf P : ℚ) ^ jexp s * J ∈ (jacs s (scaleInt (denOf P) P)).map
      (Int.castRingHom ℚ) := by
    rw [← jacs_map, scaleInt_cast, jacs_sc]
    exact List.mem_map.mpr ⟨J, hJ, rfl⟩
  obtain ⟨J', hJ', hJe⟩ := List.mem_map.mp hm
  have h0 : 0 < J' := of_decide_eq_true (List.all_eq_true.mp (elemOk_parts h).1 J' hJ')
  have : (0 : ℚ) < (denOf P : ℚ) ^ jexp s * J := by
    rw [← hJe]; simp only [eq_intCast]; exact_mod_cast h0
  exact pos_of_mul_pos_right this (pow_pos hD _).le

/-- An element that passed: the cosine of each of its angles is at most `minCos`. -/
theorem elemOk_minCos {s : Shape} {C : Claims} {P : List (List ℚ)} (h : elemOk s C P = true)
    {c : ℚ} (hc : C.minCos = some c) : ∀ p ∈ anglePairs s P,
      ((vdot p.1 p.2 : ℚ) : ℝ) ≤ c * (√((vdot p.1 p.1 : ℚ) : ℝ) * √((vdot p.2 p.2 : ℚ) : ℝ)) := by
  intro p hp
  have hD : (0 : ℚ) < denOf P := by exact_mod_cast (denOf_spec P).1
  have hm : (sc ((denOf P : ℚ) ^ pexp s) p.1, sc ((denOf P : ℚ) ^ pexp s) p.2) ∈
      (anglePairs s (scaleInt (denOf P) P)).map
        (fun q => (q.1.map (Int.castRingHom ℚ), q.2.map (Int.castRingHom ℚ))) := by
    rw [← anglePairs_map, scaleInt_cast, anglePairs_sc]
    exact List.mem_map.mpr ⟨p, hp, rfl⟩
  obtain ⟨q, hq, hqe⟩ := List.mem_map.mp hm
  have t := cosLe_cast q.1 q.2 c (List.all_eq_true.mp ((elemOk_parts h).2.1 c hc) q hq)
  simp only [Prod.mk.injEq] at hqe
  rw [hqe.1, hqe.2] at t
  exact cosLeQ_sound _ _ _ (cosLeQ_sc (pow_pos hD _) t)

/-- An element that passed: the cosine of each of its angles is at least `maxCos`. -/
theorem elemOk_maxCos {s : Shape} {C : Claims} {P : List (List ℚ)} (h : elemOk s C P = true)
    {c : ℚ} (hc : C.maxCos = some c) : ∀ p ∈ anglePairs s P,
      c * (√((vdot p.1 p.1 : ℚ) : ℝ) * √((vdot p.2 p.2 : ℚ) : ℝ)) ≤ ((vdot p.1 p.2 : ℚ) : ℝ) := by
  intro p hp
  have hD : (0 : ℚ) < denOf P := by exact_mod_cast (denOf_spec P).1
  have hm : (sc ((denOf P : ℚ) ^ pexp s) p.1, sc ((denOf P : ℚ) ^ pexp s) p.2) ∈
      (anglePairs s (scaleInt (denOf P) P)).map
        (fun q => (q.1.map (Int.castRingHom ℚ), q.2.map (Int.castRingHom ℚ))) := by
    rw [← anglePairs_map, scaleInt_cast, anglePairs_sc]
    exact List.mem_map.mpr ⟨p, hp, rfl⟩
  obtain ⟨q, hq, hqe⟩ := List.mem_map.mp hm
  have t := cosGe_cast q.1 q.2 c (List.all_eq_true.mp ((elemOk_parts h).2.2.1 c hc) q hq)
  simp only [Prod.mk.injEq] at hqe
  rw [hqe.1, hqe.2] at t
  exact cosGeQ_sound _ _ _ (cosGeQ_sc (pow_pos hD _) t)

/-- An element that passed: the square of each of its edge lengths is at most `maxEdge2`. -/
theorem elemOk_edge {s : Shape} {C : Claims} {P : List (List ℚ)} (h : elemOk s C P = true)
    {h2 : ℚ} (hh : C.maxEdge2 = some h2) : ∀ e ∈ edgeVecs s P, vdot e e ≤ h2 := by
  intro e he
  have hD : (0 : ℚ) < denOf P := by exact_mod_cast (denOf_spec P).1
  have hm : sc (denOf P : ℚ) e ∈ (edgeVecs s (scaleInt (denOf P) P)).map
      (·.map (Int.castRingHom ℚ)) := by
    rw [← edgeVecs_map, scaleInt_cast, edgeVecs_sc]
    exact List.mem_map.mpr ⟨e, he, rfl⟩
  obtain ⟨e', he', hee⟩ := List.mem_map.mp hm
  have t := of_decide_eq_true (List.all_eq_true.mp ((elemOk_parts h).2.2.2 h2 hh) e' he')
  have t' : ((vdot e' e' * (h2.den : ℤ) : ℤ) : ℚ) ≤
      ((h2.num * ((denOf P * denOf P : ℕ) : ℤ) : ℤ) : ℚ) := by exact_mod_cast t
  have hv : ((vdot e' e' : ℤ) : ℚ) = (denOf P : ℚ) * denOf P * vdot e e := by
    have := vdot_map (Int.castRingHom ℚ) e' e'
    simp only [eq_intCast] at this
    rw [← this, hee, vdot_sc]
  push_cast at t'
  rw [hv] at t'
  have hq : (0 : ℚ) < h2.den := by exact_mod_cast h2.den_pos
  have hd2 : (0 : ℚ) < denOf P * denOf P := mul_pos hD hD
  rw [← Rat.num_div_den h2, le_div_iff₀ hq]
  have : (denOf P : ℚ) * denOf P * (vdot e e * h2.den) ≤ denOf P * denOf P * h2.num := by
    linarith
  exact le_of_mul_le_mul_left this hd2

/-- A quadrilateral that passed has a positive Jacobian determinant on the whole square. -/
theorem elemOk_quad {C : Claims} {P : List (List ℚ)} (h : elemOk .quad C P = true) (ξ η : ℝ)
    (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) : 0 < quadJac P ξ η :=
  quadJac_pos P (elemOk_jac h) ξ η hξ0 hξ1 hη0 hη1

end MeshQuality

end Englib
