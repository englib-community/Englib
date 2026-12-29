/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Manufacturing.Mold
public import Englib.Manufacturing.Mold.Surface.Defs
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# A moulded part: what the checks of the surface prove

## Main statements

* `gridAll_sound`: every pair of boxes that meet is compared.
* `Mesh.noCross_sound`: no two triangles without a common corner meet (as sets of real points).
* `Mesh.wallOk_sound`: from the centre of every triangle, no point of the segment into the part,
  of the stated length, is in another triangle.
* `Mesh.fansOk_sound`: the triangles round a vertex follow each other in one ring.

## What this does not say

See `Englib.Manufacturing.Mold.Surface.Defs`: triangles with a common corner are not compared;
the wall is sampled at one point of each triangle.

## Summary

- Contents: the soundness of the grid, the separating axes, the wall segments and the rings of
  triangles of a triangle mesh
- Results: **a mesh that passes has no two crossing triangles, no pinched vertex, and no triangle
  met by the segment into the part from the centre of another**

## Field

ANZSRC 2020 `401408`
-/

@[expose] public section

namespace Englib.Manufacturing.Mold

open Std

/-! ### The grid -/

/-- The integer point `q` is in the box. -/
def Box.Has (b : Box) (q : V3) : Prop :=
  b.lo.x ≤ q.x ∧ q.x ≤ b.hi.x ∧ b.lo.y ≤ q.y ∧ q.y ≤ b.hi.y ∧ b.lo.z ≤ q.z ∧ q.z ≤ b.hi.z

/-- Two boxes have a point in common. -/
def Box.Meet (a b : Box) : Prop := ∃ q : V3, a.Has q ∧ b.Has q

/-- A cube is among the cubes of a box if its indices are between those of the corners. -/
lemma Box.mem_cells {c : Nat} {b : Box} {k : Int × Int × Int}
    (hx : cellIdx c b.lo.x ≤ k.1 ∧ k.1 ≤ cellIdx c b.hi.x)
    (hy : cellIdx c b.lo.y ≤ k.2.1 ∧ k.2.1 ≤ cellIdx c b.hi.y)
    (hz : cellIdx c b.lo.z ≤ k.2.2 ∧ k.2.2 ≤ cellIdx c b.hi.z) : k ∈ b.cells c := by
  obtain ⟨k1, k2, k3⟩ := k
  dsimp only at hx hy hz
  simp only [Box.cells, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
  exact ⟨(k1 - cellIdx c b.lo.x).toNat, by omega, (k2 - cellIdx c b.lo.y).toNat, by omega,
    (k3 - cellIdx c b.lo.z).toNat, by omega, by omega, by omega, by omega⟩

/-- The floor of a quotient grows with the number. -/
lemma cellIdx_mono {c : Nat} (hc : 0 < c) {x y : Int} (h : x ≤ y) : cellIdx c x ≤ cellIdx c y :=
  Int.ediv_le_ediv (by exact_mod_cast hc) h

/-- A step of the grid: put the index `j` in the cube `k`. -/
def addCell (j : Nat) (h : HashMap (Int × Int × Int) (List Nat)) (k : Int × Int × Int) :
    HashMap (Int × Int × Int) (List Nat) := h.insert k (j :: h.getD k [])

/-- What was in a cube stays there. -/
lemma addCell_keep (j : Nat) (h : HashMap (Int × Int × Int) (List Nat)) (k k' : Int × Int × Int)
    {x : Nat} (hx : x ∈ h.getD k' []) : x ∈ (addCell j h k).getD k' [] := by
  unfold addCell
  rw [HashMap.getD_insert]
  split
  · rename_i hk
    have : k = k' := beq_iff_eq.1 hk
    subst this
    exact List.mem_cons_of_mem _ hx
  · exact hx

/-- The index is in the cube that it was put in. -/
lemma addCell_self (j : Nat) (h : HashMap (Int × Int × Int) (List Nat)) (k : Int × Int × Int) :
    j ∈ (addCell j h k).getD k [] := by
  unfold addCell
  rw [HashMap.getD_insert]
  simp

/-- Putting an index in a list of cubes: what was there stays. -/
lemma foldl_addCell_keep (j : Nat) (ks : List (Int × Int × Int))
    (h : HashMap (Int × Int × Int) (List Nat)) (k' : Int × Int × Int) {x : Nat}
    (hx : x ∈ h.getD k' []) : x ∈ (ks.foldl (addCell j) h).getD k' [] := by
  induction ks generalizing h with
  | nil => exact hx
  | cons k ks ih => exact ih _ (addCell_keep j h k k' hx)

/-- Putting an index in a list of cubes: it is in each of them. -/
lemma foldl_addCell_mem (j : Nat) (ks : List (Int × Int × Int))
    (h : HashMap (Int × Int × Int) (List Nat)) {k : Int × Int × Int} (hk : k ∈ ks) :
    j ∈ (ks.foldl (addCell j) h).getD k [] := by
  induction ks generalizing h with
  | nil => simp at hk
  | cons k0 ks ih =>
    rcases List.mem_cons.1 hk with rfl | hk
    · exact foldl_addCell_keep j ks _ _ (addCell_self j h _)
    · exact ih _ hk

/-- The step of `gridOf`. -/
def gridStep (c cap : Nat) (B : Array Box) (h : HashMap (Int × Int × Int) (List Nat)) (j : Nat) :
    HashMap (Int × Int × Int) (List Nat) :=
  if B[j]!.ncells c ≤ cap then (B[j]!.cells c).foldl (addCell j) h else h

/-- What was in a cube of the grid stays there. -/
lemma foldl_gridStep_keep (c cap : Nat) (B : Array Box) (l : List Nat)
    (h : HashMap (Int × Int × Int) (List Nat)) (k' : Int × Int × Int) {x : Nat}
    (hx : x ∈ h.getD k' []) : x ∈ (l.foldl (gridStep c cap B) h).getD k' [] := by
  induction l generalizing h with
  | nil => exact hx
  | cons j l ih =>
    refine ih _ ?_
    unfold gridStep
    split
    · exact foldl_addCell_keep j _ _ _ hx
    · exact hx

/-- **The grid holds each box that is not too large in each of its cubes.** -/
lemma gridOf_mem (c cap : Nat) (B : Array Box) {j : Nat} (hj : j < B.size)
    (hs : B[j]!.ncells c ≤ cap) {k : Int × Int × Int} (hk : k ∈ B[j]!.cells c) :
    j ∈ (gridOf c cap B).getD k [] := by
  have key : ∀ l : List Nat, j ∈ l → ∀ h : HashMap (Int × Int × Int) (List Nat),
      j ∈ (l.foldl (gridStep c cap B) h).getD k [] := by
    intro l
    induction l with
    | nil => intro hl; simp at hl
    | cons j0 l ih =>
      intro hl h
      rcases List.mem_cons.1 hl with rfl | hl
      · refine foldl_gridStep_keep c cap B l _ k ?_
        unfold gridStep
        simp only [hs, ↓reduceIte]
        exact foldl_addCell_mem j _ _ hk
      · exact ih hl _
  have : gridOf c cap B = (List.range B.size).foldl (gridStep c cap B) {} := by
    unfold gridOf gridStep; rfl
  rw [this]
  exact key _ (List.mem_range.2 hj) _

/-- **The grid compares every pair of boxes that meet.** If `gridAll` says yes, `ok i j` holds
for each box `A i` and `B j` that have a point in common (the boxes are given by their corners, and
the cubes have a positive side). -/
theorem gridAll_sound {c cap : Nat} (hc : 0 < c) {A B : Array Box} {ok : Nat → Nat → Bool}
    (h : gridAll c cap A B ok = true) {i j : Nat} (hi : i < A.size) (hj : j < B.size)
    (hm : (A[i]!).Meet (B[j]!)) : ok i j = true := by
  unfold gridAll at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq,
    Bool.or_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  by_cases hsa : A[i]!.ncells c ≤ cap
  · by_cases hsb : B[j]!.ncells c ≤ cap
    · have hi1 := h1 i hi
      simp only [hsa, ↓reduceIte] at hi1
      obtain ⟨q, ⟨a1, a2, a3, a4, a5, a6⟩, ⟨b1, b2, b3, b4, b5, b6⟩⟩ := hm
      have hk : firstCell c A[i]! B[j]! ∈ A[i]!.cells c := by
        refine Box.mem_cells ?_ ?_ ?_ <;> simp only [firstCell] <;>
          refine ⟨cellIdx_mono hc (le_max_left _ _), cellIdx_mono hc (max_le ?_ ?_)⟩ <;> omega
      have hk' : firstCell c A[i]! B[j]! ∈ B[j]!.cells c := by
        refine Box.mem_cells ?_ ?_ ?_ <;> simp only [firstCell] <;>
          refine ⟨cellIdx_mono hc (le_max_right _ _), cellIdx_mono hc (max_le ?_ ?_)⟩ <;> omega
      have hmem := gridOf_mem c cap B hj hsb hk'
      have := (List.all_eq_true.1 ((List.all_eq_true.1 hi1) _ hk)) _ hmem
      simpa using this
    · have := (h2 j hj)
      simp only [hsb, false_or] at this
      exact this i hi
  · have hi1 := h1 i hi
    simp only [hsa, ↓reduceIte] at hi1
    exact (List.all_eq_true.1 hi1) j (List.mem_range.2 hj)

/-! ### Triangles as sets of real points -/

/-- A real point is in the triangle (the convex hull of its three corners). -/
def InTri (t : Tri3) (p : ℝ × ℝ × ℝ) : Prop :=
  ∃ l0 l1 l2 : ℝ, 0 ≤ l0 ∧ 0 ≤ l1 ∧ 0 ≤ l2 ∧ l0 + l1 + l2 = 1 ∧
    p.1 = l0 * t.1.x + l1 * t.2.1.x + l2 * t.2.2.x ∧
    p.2.1 = l0 * t.1.y + l1 * t.2.1.y + l2 * t.2.2.y ∧
    p.2.2 = l0 * t.1.z + l1 * t.2.1.z + l2 * t.2.2.z

/-- A weighted mean of three numbers is between the least and the greatest. -/
lemma mean3_bounds {l0 l1 l2 d0 d1 d2 lo hi : ℝ} (h0 : 0 ≤ l0) (h1 : 0 ≤ l1) (h2 : 0 ≤ l2)
    (hs : l0 + l1 + l2 = 1) (a0 : lo ≤ d0) (a1 : lo ≤ d1) (a2 : lo ≤ d2) (b0 : d0 ≤ hi)
    (b1 : d1 ≤ hi) (b2 : d2 ≤ hi) : lo ≤ l0 * d0 + l1 * d1 + l2 * d2 ∧
      l0 * d0 + l1 * d1 + l2 * d2 ≤ hi := by
  have e1 : l0 * lo + l1 * lo + l2 * lo = lo := by rw [← add_mul, ← add_mul, hs, one_mul]
  have e2 : l0 * hi + l1 * hi + l2 * hi = hi := by rw [← add_mul, ← add_mul, hs, one_mul]
  constructor
  · linarith [mul_le_mul_of_nonneg_left a0 h0, mul_le_mul_of_nonneg_left a1 h1,
      mul_le_mul_of_nonneg_left a2 h2]
  · linarith [mul_le_mul_of_nonneg_left b0 h0, mul_le_mul_of_nonneg_left b1 h1,
      mul_le_mul_of_nonneg_left b2 h2]

/-- A comparison of whole numbers, as real numbers. -/
lemma cle {x y : Int} (h : x ≤ y) : (x : ℝ) ≤ y := by exact_mod_cast h

/-- The least and the greatest of three numbers bound each. -/
lemma minmax3 (d0 d1 d2 : Int) : min d0 (min d1 d2) ≤ d0 ∧ min d0 (min d1 d2) ≤ d1 ∧
    min d0 (min d1 d2) ≤ d2 ∧ d0 ≤ max d0 (max d1 d2) ∧ d1 ≤ max d0 (max d1 d2) ∧
    d2 ≤ max d0 (max d1 d2) := by omega

/-- The scalar product of a real point of the triangle with `a` is between the least and the
greatest value on the corners. -/
lemma InTri.range_bounds {a : V3} {t : Tri3} {p : ℝ × ℝ × ℝ} (h : InTri t p) :
    ((t.range a).1 : ℝ) ≤ a.x * p.1 + a.y * p.2.1 + a.z * p.2.2 ∧
      a.x * p.1 + a.y * p.2.1 + a.z * p.2.2 ≤ ((t.range a).2 : ℝ) := by
  obtain ⟨l0, l1, l2, h0, h1, h2, hs, hx, hy, hz⟩ := h
  have e : a.x * p.1 + a.y * p.2.1 + a.z * p.2.2 = l0 * ((a.dot t.1 : Int) : ℝ) +
      l1 * ((a.dot t.2.1 : Int) : ℝ) + l2 * ((a.dot t.2.2 : Int) : ℝ) := by
    rw [hx, hy, hz]; simp only [V3.dot]; push_cast; ring
  rw [e]
  obtain ⟨m0, m1, m2, M0, M1, M2⟩ := minmax3 (a.dot t.1) (a.dot t.2.1) (a.dot t.2.2)
  simp only [Tri3.range]
  exact mean3_bounds h0 h1 h2 hs (by exact_mod_cast m0) (by exact_mod_cast m1)
    (by exact_mod_cast m2) (by exact_mod_cast M0) (by exact_mod_cast M1) (by exact_mod_cast M2)

/-- **A separating direction is right**: if the scalar products with `a` on one triangle are all
below those on the other, no point is in both. -/
theorem sepBy_sound {a : V3} {p q : Tri3} (h : sepBy a p q = true) {x y : ℝ × ℝ × ℝ}
    (hx : InTri p x) (hy : InTri q y) : x ≠ y := by
  intro hxy
  subst hxy
  have b1 := hx.range_bounds (a := a)
  have b2 := hy.range_bounds (a := a)
  simp only [sepBy, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h | h
  · have : (((p.range a).2 : Int) : ℝ) < ((q.range a).1 : Int) := by exact_mod_cast h
    linarith [b1.2, b2.1]
  · have : (((q.range a).2 : Int) : ℝ) < ((p.range a).1 : Int) := by exact_mod_cast h
    linarith [b1.1, b2.2]

/-- **Two triangles that are apart do not meet.** -/
theorem apart_sound {p q : Tri3} (h : apart p q = true) {x y : ℝ × ℝ × ℝ} (hx : InTri p x)
    (hy : InTri q y) : x ≠ y := by
  unfold apart at h
  obtain ⟨a, -, ha⟩ := List.any_eq_true.1 h
  exact sepBy_sound ha hx hy

/-- A real point of the triangle is in its box. -/
lemma InTri.in_box {t : Tri3} {p : ℝ × ℝ × ℝ} (h : InTri t p) :
    (t.box.lo.x : ℝ) ≤ p.1 ∧ p.1 ≤ t.box.hi.x ∧ (t.box.lo.y : ℝ) ≤ p.2.1 ∧ p.2.1 ≤ t.box.hi.y ∧
      (t.box.lo.z : ℝ) ≤ p.2.2 ∧ p.2.2 ≤ t.box.hi.z := by
  obtain ⟨l0, l1, l2, h0, h1, h2, hs, hx, hy, hz⟩ := h
  simp only [Tri3.box]
  obtain ⟨a0, a1, a2, A0, A1, A2⟩ := minmax3 t.1.x t.2.1.x t.2.2.x
  obtain ⟨b0, b1, b2, B0, B1, B2⟩ := minmax3 t.1.y t.2.1.y t.2.2.y
  obtain ⟨c0, c1, c2, C0, C1, C2⟩ := minmax3 t.1.z t.2.1.z t.2.2.z
  have ex := mean3_bounds (lo := ((min t.1.x (min t.2.1.x t.2.2.x) : Int) : ℝ))
    (hi := ((max t.1.x (max t.2.1.x t.2.2.x) : Int) : ℝ)) h0 h1 h2 hs (cle a0) (cle a1)
    (cle a2) (cle A0) (cle A1) (cle A2)
  have ey := mean3_bounds (lo := ((min t.1.y (min t.2.1.y t.2.2.y) : Int) : ℝ))
    (hi := ((max t.1.y (max t.2.1.y t.2.2.y) : Int) : ℝ)) h0 h1 h2 hs (cle b0) (cle b1)
    (cle b2) (cle B0) (cle B1) (cle B2)
  have ez := mean3_bounds (lo := ((min t.1.z (min t.2.1.z t.2.2.z) : Int) : ℝ))
    (hi := ((max t.1.z (max t.2.1.z t.2.2.z) : Int) : ℝ)) h0 h1 h2 hs (cle c0) (cle c1)
    (cle c2) (cle C0) (cle C1) (cle C2)
  rw [hx]; rw [hy]; rw [hz]
  exact ⟨ex.1, ex.2, ey.1, ey.2, ez.1, ez.2⟩

/-- Two boxes that hold the same real point meet in a point with whole coordinates. -/
lemma Box.meet_of_point {a b : Box} {p : ℝ × ℝ × ℝ}
    (ha : (a.lo.x : ℝ) ≤ p.1 ∧ p.1 ≤ a.hi.x ∧ (a.lo.y : ℝ) ≤ p.2.1 ∧ p.2.1 ≤ a.hi.y ∧
      (a.lo.z : ℝ) ≤ p.2.2 ∧ p.2.2 ≤ a.hi.z)
    (hb : (b.lo.x : ℝ) ≤ p.1 ∧ p.1 ≤ b.hi.x ∧ (b.lo.y : ℝ) ≤ p.2.1 ∧ p.2.1 ≤ b.hi.y ∧
      (b.lo.z : ℝ) ≤ p.2.2 ∧ p.2.2 ≤ b.hi.z) : a.Meet b := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := ha
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb
  have x1 : max a.lo.x b.lo.x ≤ a.hi.x := by
    have : ((max a.lo.x b.lo.x : Int) : ℝ) ≤ a.hi.x := by
      rw [Int.cast_max]; exact max_le (_root_.le_trans a1 a2) (_root_.le_trans b1 a2)
    exact_mod_cast this
  have x2 : max a.lo.x b.lo.x ≤ b.hi.x := by
    have : ((max a.lo.x b.lo.x : Int) : ℝ) ≤ b.hi.x := by
      rw [Int.cast_max]; exact max_le (_root_.le_trans a1 b2) (_root_.le_trans b1 b2)
    exact_mod_cast this
  have y1 : max a.lo.y b.lo.y ≤ a.hi.y := by
    have : ((max a.lo.y b.lo.y : Int) : ℝ) ≤ a.hi.y := by
      rw [Int.cast_max]; exact max_le (_root_.le_trans a3 a4) (_root_.le_trans b3 a4)
    exact_mod_cast this
  have y2 : max a.lo.y b.lo.y ≤ b.hi.y := by
    have : ((max a.lo.y b.lo.y : Int) : ℝ) ≤ b.hi.y := by
      rw [Int.cast_max]; exact max_le (_root_.le_trans a3 b4) (_root_.le_trans b3 b4)
    exact_mod_cast this
  have z1 : max a.lo.z b.lo.z ≤ a.hi.z := by
    have : ((max a.lo.z b.lo.z : Int) : ℝ) ≤ a.hi.z := by
      rw [Int.cast_max]; exact max_le (_root_.le_trans a5 a6) (_root_.le_trans b5 a6)
    exact_mod_cast this
  have z2 : max a.lo.z b.lo.z ≤ b.hi.z := by
    have : ((max a.lo.z b.lo.z : Int) : ℝ) ≤ b.hi.z := by
      rw [Int.cast_max]; exact max_le (_root_.le_trans a5 b6) (_root_.le_trans b5 b6)
    exact_mod_cast this
  refine ⟨⟨max a.lo.x b.lo.x, max a.lo.y b.lo.y, max a.lo.z b.lo.z⟩, ?_, ?_⟩
  · exact ⟨le_max_left _ _, x1, le_max_left _ _, y1, le_max_left _ _, z1⟩
  · exact ⟨le_max_right _ _, x2, le_max_right _ _, y2, le_max_right _ _, z2⟩

/-- The box of the triangle `i` of the list of boxes. -/
lemma Mesh.boxes_get (m : Mesh) {i : Nat} (hi : i < m.tris.size) :
    m.boxes[i]! = (m.tri3 m.tris[i]!).box := by
  simp [Mesh.boxes, hi]

/-- **No two triangles cross.** If `noCross` says yes, two triangles of the mesh (the `i`-th and
the `j`-th, `i < j`) that have no corner in common have no point in common. -/
theorem Mesh.noCross_sound {m : Mesh} {c : Nat} (h : m.noCross c = true) {i j : Nat}
    (hij : i < j) (hj : j < m.tris.size) (hs : sharesVertex m.tris[i]! m.tris[j]! = false)
    {x y : ℝ × ℝ × ℝ} (hx : InTri (m.tri3 m.tris[i]!) x) (hy : InTri (m.tri3 m.tris[j]!) y) :
    x ≠ y := by
  intro hxy
  subst hxy
  unfold Mesh.noCross at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have hi : i < m.tris.size := Nat.lt_trans hij hj
  have hm : (m.boxes[i]!).Meet (m.boxes[j]!) := by
    rw [m.boxes_get hi, m.boxes_get hj]
    exact Box.meet_of_point hx.in_box hy.in_box
  have hsz : m.boxes.size = m.tris.size := by simp [Mesh.boxes]
  have := gridAll_sound h.1 h.2 (by rw [hsz]; exact hi) (by rw [hsz]; exact hj) hm
  have hd : decide (i < j) = true := decide_eq_true hij
  simp only [hd, hs, Bool.not_true, Bool.false_or] at this
  exact apart_sound this hx hy rfl

/-! ### The wall -/

/-- The point of the inward segment from the centre of a triangle: the centre minus `s` times the
vector `n` (its normal, twice the area). -/
noncomputable def Tri3.wallPoint (t : Tri3) (s : ℝ) : ℝ × ℝ × ℝ :=
  (((t.1.x + t.2.1.x + t.2.2.x : Int) : ℝ) / 3 - s * (t.normal.x : ℝ),
    ((t.1.y + t.2.1.y + t.2.2.y : Int) : ℝ) / 3 - s * (t.normal.y : ℝ),
    ((t.1.z + t.2.1.z + t.2.2.z : Int) : ℝ) / 3 - s * (t.normal.z : ℝ))

/-- The squared length of a vector is not negative. -/
lemma V3.dot_self_nonneg (n : V3) : 0 ≤ n.dot n := by
  simp only [V3.dot]; nlinarith [mul_self_nonneg n.x, mul_self_nonneg n.y, mul_self_nonneg n.z]

/-- What the segment of a triangle is, when there is one. -/
lemma Tri3.segment_spec {t : Tri3} {w σ : Nat} {a b : V3} (h : t.segment w = some (σ, a, b)) :
    0 < σ ∧ (σ : Int) * σ ≤ t.normal.dot t.normal ∧
      a = ⟨(σ : Int) * (t.1.x + t.2.1.x + t.2.2.x), (σ : Int) * (t.1.y + t.2.1.y + t.2.2.y),
        (σ : Int) * (t.1.z + t.2.1.z + t.2.2.z)⟩ ∧
      b = ⟨a.x - 3 * (w : Int) * t.normal.x, a.y - 3 * (w : Int) * t.normal.y,
        a.z - 3 * (w : Int) * t.normal.z⟩ := by
  simp only [Tri3.segment] at h
  split at h
  · simp at h
  · rename_i hc
    obtain ⟨hc0, hc1⟩ : ¬ isqrt ((t.normal.dot t.normal).toNat) = 0 ∧
        isqrt ((t.normal.dot t.normal).toNat) * isqrt ((t.normal.dot t.normal).toNat) ≤
          (t.normal.dot t.normal).toNat := by simpa using hc
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    refine ⟨Nat.pos_of_ne_zero hc0, ?_, rfl, rfl⟩
    have := V3.dot_self_nonneg t.normal
    have h2 : ((isqrt ((t.normal.dot t.normal).toNat) *
        isqrt ((t.normal.dot t.normal).toNat) : Nat) : Int) ≤
        ((t.normal.dot t.normal).toNat : Int) := by exact_mod_cast hc1
    rw [Int.toNat_of_nonneg this] at h2
    exact_mod_cast h2

/-- The floor of a quotient, as real numbers. -/
lemma floor_cast_le (x : Int) {d : Nat} (hd : 0 < d) :
    ((x / (d : Int) : Int) : ℝ) ≤ (x : ℝ) / d := by
  have h := Int.ediv_mul_le x (b := (d : Int)) (by omega)
  have h2 : ((x / (d : Int) : Int) : ℝ) * d ≤ x := by exact_mod_cast h
  rw [le_div_iff₀ (by exact_mod_cast hd)]
  exact h2

/-- The quotient is at most the least whole number above it. -/
lemma le_ceilDiv_cast (x : Int) {d : Nat} (hd : 0 < d) : (x : ℝ) / d ≤ (ceilDiv x d : ℝ) := by
  have h := floor_cast_le (-x) hd
  unfold ceilDiv
  push_cast at h ⊢
  rw [neg_div] at h
  linarith

/-- A point on the segment between two ends, seen in the scale `d`, is in the box of the
segment: one coordinate. -/
lemma coord_in_box {d : Nat} (hd : 0 < d) (a b : Int) {l : ℝ} (h0 : 0 ≤ l)
    (h1 : l ≤ 1) :
    ((min (a / (d : Int)) (b / (d : Int)) : Int) : ℝ) ≤
      (1 - l) * ((a : ℝ) / d) + l * ((b : ℝ) / d) ∧
    (1 - l) * ((a : ℝ) / d) + l * ((b : ℝ) / d) ≤
      ((max (ceilDiv a d) (ceilDiv b d) : Int) : ℝ) := by
  have fa := floor_cast_le a hd
  have fb := floor_cast_le b hd
  have ca := le_ceilDiv_cast a hd
  have cb := le_ceilDiv_cast b hd
  have m1 : ((min (a / (d : Int)) (b / (d : Int)) : Int) : ℝ) ≤ ((a / (d : Int) : Int) : ℝ) :=
    cle (min_le_left _ _)
  have m2 : ((min (a / (d : Int)) (b / (d : Int)) : Int) : ℝ) ≤ ((b / (d : Int) : Int) : ℝ) :=
    cle (min_le_right _ _)
  have M1 : (ceilDiv a d : ℝ) ≤ ((max (ceilDiv a d) (ceilDiv b d) : Int) : ℝ) :=
    cle (le_max_left _ _)
  have M2 : (ceilDiv b d : ℝ) ≤ ((max (ceilDiv a d) (ceilDiv b d) : Int) : ℝ) :=
    cle (le_max_right _ _)
  have h1' : 0 ≤ 1 - l := by linarith
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left (_root_.le_trans m1 fa) h1',
    mul_le_mul_of_nonneg_left (_root_.le_trans m2 fb) h0,
    mul_le_mul_of_nonneg_left (_root_.le_trans ca M1) h1',
    mul_le_mul_of_nonneg_left (_root_.le_trans cb M2) h0]

/-- The weight of the far end of the segment at a point of it: `σ s / w`, at most 1 when `σ s ≤ w`
(and 0 for a segment of length 0). -/
lemma wall_weight {σ w : Nat} (hσ : 0 < σ) {s : ℝ} (hs0 : 0 ≤ s) (hs : (σ : ℝ) * s ≤ w) :
    ∃ l : ℝ, 0 ≤ l ∧ l ≤ 1 ∧ l * w = σ * s := by
  by_cases hw : w = 0
  · subst hw
    refine ⟨0, le_rfl, zero_le_one, ?_⟩
    have : (σ : ℝ) * s ≤ 0 := by simpa using hs
    have h2 : 0 ≤ (σ : ℝ) * s := by positivity
    simp only [Nat.cast_zero, mul_zero]
    linarith
  · have hwp : (0 : ℝ) < w := by exact_mod_cast Nat.pos_of_ne_zero hw
    exact ⟨σ * s / w, by positivity, (div_le_one hwp).2 hs, div_mul_cancel₀ _ hwp.ne'⟩

/-- The point of a triangle, scaled. -/
lemma InTri.scale {q : Tri3} {p : ℝ × ℝ × ℝ} (h : InTri q p) (d : Nat) :
    InTri (q.scale d) ((d : ℝ) * p.1, (d : ℝ) * p.2.1, (d : ℝ) * p.2.2) := by
  obtain ⟨l0, l1, l2, h0, h1, h2, hs, hx, hy, hz⟩ := h
  refine ⟨l0, l1, l2, h0, h1, h2, hs, ?_, ?_, ?_⟩ <;>
    simp only [Tri3.scale] <;> push_cast
  · rw [hx]; ring
  · rw [hy]; ring
  · rw [hz]; ring

/-- The entry of a mapped array. -/
lemma getElem!_map' {α β : Type} [Inhabited α] [Inhabited β] (as : Array α) (f : α → β) {i : Nat}
    (hi : i < as.size) : (as.map f)[i]! = f as[i]! := by
  simp [getElem!_pos, hi]

/-- The segment of the triangle `i` is in its entry of the table of segments. -/
lemma Mesh.segments_get (m : Mesh) (w : Nat) {i : Nat} (hi : i < m.tris.size) :
    (m.segments w)[i]! = match (m.tri3 m.tris[i]!).segment w with
      | none => none
      | some (s, a, b) => some (s, a, b, segBox (3 * s) a b) := by
  simp [Mesh.segments, hi]
  rfl

/-- **A thin wall is seen.** If `wallOk` says yes, then for every triangle `i` of the mesh, and
every `s ≥ 0` with `s² |n|² ≤ w²` (so that the point is at most `w` away from the centre, `n` being
the normal of the triangle, of length twice its area), the point `centre − s n` is in no other
triangle. -/
theorem Mesh.wallOk_sound {m : Mesh} {w c : Nat} (h : m.wallOk w c = true) {i j : Nat}
    (hi : i < m.tris.size) (hj : j < m.tris.size) (hne : i ≠ j) {s : ℝ} (hs0 : 0 ≤ s)
    (hs : s ^ 2 * (((m.tri3 m.tris[i]!).normal.dot (m.tri3 m.tris[i]!).normal : Int) : ℝ) ≤
      (w : ℝ) ^ 2) {y : ℝ × ℝ × ℝ} (hy : InTri (m.tri3 m.tris[j]!) y) :
    y ≠ (m.tri3 m.tris[i]!).wallPoint s := by
  intro hyp
  unfold Mesh.wallOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hc, hall⟩, hgrid⟩ := h
  have hSsz : (m.segments w).size = m.tris.size := by simp [Mesh.segments]
  have hSome : ((m.segments w)[i]!).isSome = true := by
    have := Array.all_eq_true.1 hall i (by rw [hSsz]; exact hi)
    simpa [getElem!_pos, hSsz, hi] using this
  have hsegS := m.segments_get w hi
  cases hsg : (m.tri3 m.tris[i]!).segment w with
  | none => rw [hsegS, hsg] at hSome; simp at hSome
  | some r =>
  obtain ⟨σ, a, b⟩ := r
  rw [hsegS, hsg] at hSome
  have hSi : (m.segments w)[i]! = some (σ, a, b, segBox (3 * σ) a b) := by rw [hsegS, hsg]
  obtain ⟨hσ, hσnn, ha, hb⟩ := Tri3.segment_spec hsg
  set T := m.tri3 m.tris[i]! with hT
  have hσp : (0 : ℝ) < σ := by exact_mod_cast hσ
  have hσnn' : (σ : ℝ) * σ ≤ ((T.normal.dot T.normal : Int) : ℝ) := by exact_mod_cast hσnn
  have hσs : (σ : ℝ) * s ≤ w := by
    by_contra hlt
    push Not at hlt
    have hw0 : (0 : ℝ) ≤ w := Nat.cast_nonneg w
    nlinarith [mul_nonneg hs0 hs0, mul_le_mul_of_nonneg_left hσnn' (mul_nonneg hs0 hs0)]
  obtain ⟨l, hl0, hl1, hlw⟩ := wall_weight hσ hs0 hσs
  have hd0 : (3 * (σ : ℝ)) ≠ 0 := by positivity
  -- the point P, and the same point in the scale 3 σ
  set P := T.wallPoint s with hP
  have e1 : (3 * (σ : ℝ)) * P.1 = (1 - l) * (a.x : ℝ) + l * (b.x : ℝ) := by
    simp only [hP, Tri3.wallPoint, ha, hb]; push_cast
    linear_combination (3 * (T.normal.x : ℝ)) * hlw
  have e2 : (3 * (σ : ℝ)) * P.2.1 = (1 - l) * (a.y : ℝ) + l * (b.y : ℝ) := by
    simp only [hP, Tri3.wallPoint, ha, hb]; push_cast
    linear_combination (3 * (T.normal.y : ℝ)) * hlw
  have e3 : (3 * (σ : ℝ)) * P.2.2 = (1 - l) * (a.z : ℝ) + l * (b.z : ℝ) := by
    simp only [hP, Tri3.wallPoint, ha, hb]; push_cast
    linear_combination (3 * (T.normal.z : ℝ)) * hlw
  have hseg : InTri (a, b, b) (3 * (σ : ℝ) * P.1, 3 * (σ : ℝ) * P.2.1, 3 * (σ : ℝ) * P.2.2) := by
    refine ⟨1 - l, l, 0, by linarith, hl0, le_rfl, by ring, ?_, ?_, ?_⟩
    · linarith [e1]
    · linarith [e2]
    · linarith [e3]
  -- the box of the segment holds P
  have hd : 0 < 3 * σ := by omega
  have hdR : ((3 * σ : Nat) : ℝ) = 3 * (σ : ℝ) := by push_cast; ring
  have hq : ∀ (A B : Int) (p : ℝ), 3 * (σ : ℝ) * p = (1 - l) * (A : ℝ) + l * (B : ℝ) →
      ((min (A / ((3 * σ : Nat) : Int)) (B / ((3 * σ : Nat) : Int)) : Int) : ℝ) ≤ p ∧
        p ≤ ((max (ceilDiv A (3 * σ)) (ceilDiv B (3 * σ)) : Int) : ℝ) := by
    intro A B p hp
    have hpe : p = (1 - l) * ((A : ℝ) / ((3 * σ : Nat) : ℝ)) +
        l * ((B : ℝ) / ((3 * σ : Nat) : ℝ)) := by
      rw [hdR]
      field_simp
      linarith
    rw [hpe]
    exact coord_in_box hd A B hl0 hl1
  have hbx := hq _ _ _ e1
  have hby := hq _ _ _ e2
  have hbz := hq _ _ _ e3
  -- the two boxes meet at P, so the grid compared the segment and the triangle
  have hA : ((m.segments w).map fun (o : Option (Nat × V3 × V3 × Box)) =>
      (o.map fun (x : Nat × V3 × V3 × Box) => x.2.2.2).getD ⟨⟨0, 0, 0⟩, ⟨0, 0, 0⟩⟩)[i]! =
      segBox (3 * σ) a b := by
    rw [getElem!_map' _ _ (by rw [hSsz]; exact hi), hSi]; rfl
  have hyP : y = P := hyp
  have hboxj := (hyP ▸ hy : InTri (m.tri3 m.tris[j]!) P).in_box
  have hmeet : (((m.segments w).map fun (o : Option (Nat × V3 × V3 × Box)) =>
      (o.map fun (x : Nat × V3 × V3 × Box) => x.2.2.2).getD ⟨⟨0, 0, 0⟩, ⟨0, 0, 0⟩⟩)[i]!).Meet
      (m.boxes[j]!) := by
    rw [hA, m.boxes_get hj]
    exact Box.meet_of_point ⟨hbx.1, hbx.2, hby.1, hby.2, hbz.1, hbz.2⟩ hboxj
  have hok := gridAll_sound hc hgrid (by simp [hSsz, hi]) (by simp [Mesh.boxes, hj]) hmeet
  rw [hSi] at hok
  have hij : (i == j) = false := by simpa using hne
  simp only [hij, Bool.false_or] at hok
  obtain ⟨ax, -, hax⟩ := List.any_eq_true.1 hok
  have hscaled := hy.scale (3 * σ)
  rw [hyP] at hscaled
  simp only [hdR] at hscaled
  exact sepBy_sound hax hseg hscaled rfl

/-! ### The rings of triangles round a vertex -/

/-- The triangle with the corners `v, b, c`, in this order going round (any corner may come
first). -/
def Mesh.Rot (m : Mesh) (v b c : Nat) : Prop :=
  ∃ t ∈ m.tris.toList, t = (v, b, c) ∨ t = (b, c, v) ∨ t = (c, v, b)

/-- The table of third corners holds only true triangles. -/
lemma Mesh.thirds_sound {m : Mesh} {a b c : Nat} (h : m.thirds[(a, b)]? = some c) :
    m.Rot a b c := by
  unfold Mesh.thirds at h
  rw [← Array.foldl_toList] at h
  have key : ∀ (l : List (Nat × Nat × Nat)), (∀ t ∈ l, t ∈ m.tris.toList) →
      ∀ (g : HashMap (Nat × Nat) Nat), (∀ a b c, g[(a, b)]? = some c → m.Rot a b c) →
      ∀ a b c, (l.foldl (fun h (t : Nat × Nat × Nat) =>
        ((h.insert (t.1, t.2.1) t.2.2).insert (t.2.1, t.2.2) t.1).insert (t.2.2, t.1) t.2.1)
          g)[(a, b)]? = some c → m.Rot a b c := by
    intro l
    induction l with
    | nil => intro _ g hg; exact hg
    | cons t l ih =>
      intro hl g hg
      refine ih (fun u hu => hl u (List.mem_cons_of_mem _ hu)) _ ?_
      obtain ⟨x, y, z⟩ := t
      intro a' b' c' h'
      have ht : (x, y, z) ∈ m.tris.toList := hl _ (List.mem_cons_self ..)
      simp only [HashMap.getElem?_insert] at h'
      by_cases e3 : ((z, x) == (a', b')) = true
      · simp only [e3] at h'
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (beq_iff_eq.1 e3)
        cases h'; exact ⟨_, ht, Or.inr (Or.inl rfl)⟩
      · simp only [e3] at h'
        by_cases e2 : ((y, z) == (a', b')) = true
        · simp only [e2] at h'
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (beq_iff_eq.1 e2)
          cases h'; exact ⟨_, ht, Or.inr (Or.inr rfl)⟩
        · simp only [e2] at h'
          by_cases e1 : ((x, y) == (a', b')) = true
          · simp only [e1] at h'
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (beq_iff_eq.1 e1)
            cases h'; exact ⟨_, ht, Or.inl rfl⟩
          · simp only [e1] at h'
            exact hg _ _ _ h'
  exact key _ (fun t ht => ht) {} (by intro a b c h; simp at h) a b c h

/-- `v → w` is an edge of a triangle of the mesh. -/
def Mesh.Edge (m : Mesh) (v w : Nat) : Prop :=
  ∃ x y z, (x, y, z) ∈ m.tris.toList ∧ ((v, w) = (x, y) ∨ (v, w) = (y, z) ∨ (v, w) = (z, x))

/-- A triangle that goes round `v → b` has the edge `v → b`. -/
lemma Mesh.Rot.edge {m : Mesh} {v b c : Nat} (h : m.Rot v b c) : m.Edge v b := by
  obtain ⟨⟨x, y, z⟩, ht, h | h | h⟩ := h
  · cases h; exact ⟨_, _, _, ht, Or.inl rfl⟩
  · cases h; exact ⟨_, _, _, ht, Or.inr (Or.inr rfl)⟩
  · cases h; exact ⟨_, _, _, ht, Or.inr (Or.inl rfl)⟩

/-- **The triangles round a vertex form one ring**: of the edges that leave `v`, one, `v → b0`,
is such that every other edge `v → w` is met by going from the triangle of `v → b0` to the
triangle that has the edge `v → c`, where `c` is the third corner of the one before, and so on. -/
def Mesh.Fans (m : Mesh) : Prop :=
  ∀ v w, m.Edge v w → ∃ b0, m.Edge v b0 ∧
    ∀ w', m.Edge v w' → Relation.ReflTransGen (fun x y => m.Rot v x y) b0 w'

/-- The walk round a vertex only visits edges reached from where it started. -/
lemma fanWalk_sound {m : Mesh} {v b0 : Nat} (hth : ∀ a b c, m.thirds[(a, b)]? = some c →
    m.Rot a b c) :
    ∀ (f cur : Nat) (vis : HashSet (Nat × Nat)),
      Relation.ReflTransGen (fun x y => m.Rot v x y) b0 cur →
      (∀ x, vis.contains (v, x) = true → Relation.ReflTransGen (fun x y => m.Rot v x y) b0 x) →
      ∀ x, (fanWalk m.thirds v b0 f cur vis).contains (v, x) = true →
        Relation.ReflTransGen (fun x y => m.Rot v x y) b0 x := by
  intro f
  induction f with
  | zero => intro cur vis _ hv x hx; exact hv x hx
  | succ f ih =>
    intro cur vis hc hv x hx
    simp only [fanWalk] at hx
    have hv' : ∀ x, (vis.insert (v, cur)).contains (v, x) = true →
        Relation.ReflTransGen (fun x y => m.Rot v x y) b0 x := by
      intro y hy
      rw [HashSet.contains_insert] at hy
      simp only [Bool.or_eq_true, beq_iff_eq, Prod.mk.injEq, true_and] at hy
      rcases hy with h | h
      · exact h ▸ hc
      · exact hv y h
    split at hx
    · exact hv' x hx
    · rename_i c hcth
      split_ifs at hx
      · exact hv' x hx
      · exact ih c _ (hc.tail (hth _ _ _ hcth)) hv' x hx

/-- The walk round `v` adds no edge that leaves another vertex. -/
lemma fanWalk_other (th : HashMap (Nat × Nat) Nat) (v b0 : Nat) :
    ∀ (f cur : Nat) (vis : HashSet (Nat × Nat)) (u x : Nat), u ≠ v →
      (fanWalk th v b0 f cur vis).contains (u, x) = true → vis.contains (u, x) = true := by
  intro f
  induction f with
  | zero => intro cur vis u x _ hx; exact hx
  | succ f ih =>
    intro cur vis u x hu hx
    simp only [fanWalk] at hx
    have step : (vis.insert (v, cur)).contains (u, x) = true → vis.contains (u, x) = true := by
      intro hy
      rw [HashSet.contains_insert] at hy
      simp only [Bool.or_eq_true, beq_iff_eq, Prod.mk.injEq] at hy
      rcases hy with h | h
      · exact absurd h.1.symm hu
      · exact h
    split at hx
    · exact step hx
    · split_ifs at hx
      · exact step hx
      · exact step (ih _ _ _ _ hu hx)

/-- **No pinched vertex**: if `fansOk` says yes, the triangles round every vertex form one ring
(every edge that leaves the vertex is reached from the first one by going round). -/
theorem Mesh.fansOk_sound {m : Mesh} (h : m.fansOk = true) : m.Fans := by
  have hth : ∀ a b c, m.thirds[(a, b)]? = some c → m.Rot a b c := fun a b c h => Mesh.thirds_sound h
  -- what the walks have visited
  have inv : ∀ v x, m.fanEdges.contains (v, x) = true →
      ∃ b0, m.firstOut[v]? = some b0 ∧
        Relation.ReflTransGen (fun x y => m.Rot v x y) b0 x := by
    unfold Mesh.fanEdges
    simp only
    rw [← Array.foldl_toList]
    have hwalk : ∀ vis : HashSet (Nat × Nat), (∀ v x, vis.contains (v, x) = true →
        ∃ b0, m.firstOut[v]? = some b0 ∧ Relation.ReflTransGen (fun x y => m.Rot v x y) b0 x) →
        ∀ u, ∀ v x, (fanVisit m.thirds m.firstOut (3 * m.tris.size + 1) vis u).contains
          (v, x) = true →
        ∃ b0, m.firstOut[v]? = some b0 ∧ Relation.ReflTransGen (fun x y => m.Rot v x y) b0 x := by
      intro vis hvis u v x hx
      unfold fanVisit at hx
      split at hx
      · exact hvis v x hx
      · rename_i b0 hb0
        split_ifs at hx
        · exact hvis v x hx
        · by_cases hv : v = u
          · subst hv
            refine ⟨b0, hb0, fanWalk_sound hth _ _ _ Relation.ReflTransGen.refl ?_ x hx⟩
            intro y hy
            obtain ⟨b1, hb1, hr⟩ := hvis v y hy
            rw [hb0] at hb1; cases hb1; exact hr
          · exact hvis v x (fanWalk_other _ _ _ _ _ _ _ _ hv hx)
    have key : ∀ (l : List (Nat × Nat × Nat)) (vis : HashSet (Nat × Nat)),
        (∀ v x, vis.contains (v, x) = true →
          ∃ b0, m.firstOut[v]? = some b0 ∧ Relation.ReflTransGen (fun x y => m.Rot v x y) b0 x) →
        ∀ v x, (l.foldl (fun vis (t : Nat × Nat × Nat) =>
          fanVisit m.thirds m.firstOut (3 * m.tris.size + 1)
            (fanVisit m.thirds m.firstOut (3 * m.tris.size + 1)
            (fanVisit m.thirds m.firstOut (3 * m.tris.size + 1) vis t.1) t.2.1) t.2.2) vis).contains
          (v, x) = true →
          ∃ b0, m.firstOut[v]? = some b0 ∧ Relation.ReflTransGen (fun x y => m.Rot v x y) b0 x := by
      intro l
      induction l with
      | nil => intro vis hvis; exact hvis
      | cons t l ih =>
        intro vis hvis
        exact ih _ (hwalk _ (hwalk _ (hwalk _ hvis _) _) _)
    exact key _ {} (by intro v x hx; simp at hx)
  unfold Mesh.fansOk at h
  simp only [Array.all_eq_true, Bool.and_eq_true] at h
  intro v w hvw
  obtain ⟨x, y, z, ht, hv⟩ := hvw
  have hmem : ∀ (a b c : Nat), (a, b, c) ∈ m.tris.toList → m.fanEdges.contains (a, b) = true ∧
      m.fanEdges.contains (b, c) = true ∧ m.fanEdges.contains (c, a) = true := by
    intro a b c hm
    obtain ⟨i, hi, hie⟩ := List.getElem_of_mem hm
    have := h i (by simpa using hi)
    simp only [Array.getElem_toList] at hie
    rw [hie] at this
    obtain ⟨⟨h1, h2⟩, h3⟩ := this
    exact ⟨h1, h2, h3⟩
  -- every edge of the mesh is in the visited set, so reached from the first edge
  have hall : ∀ w', m.Edge v w' → ∃ b0, m.firstOut[v]? = some b0 ∧
      Relation.ReflTransGen (fun x y => m.Rot v x y) b0 w' := by
    intro w' ⟨x', y', z', ht', hv'⟩
    obtain ⟨e1, e2, e3⟩ := hmem _ _ _ ht'
    rcases hv' with hv' | hv' | hv'
    · cases hv'; exact inv _ _ e1
    · cases hv'; exact inv _ _ e2
    · cases hv'; exact inv _ _ e3
  obtain ⟨b0, hb0, hr⟩ := hall w ⟨x, y, z, ht, hv⟩
  refine ⟨b0, ?_, fun w' hw' => ?_⟩
  · rcases Relation.ReflTransGen.cases_head_iff.1 hr with h | ⟨c, hc, -⟩
    · exact h ▸ ⟨x, y, z, ht, hv⟩
    · exact hc.edge
  · obtain ⟨b1, hb1, hr'⟩ := hall w' hw'
    rw [hb0] at hb1; cases hb1; exact hr'

end Englib.Manufacturing.Mold
