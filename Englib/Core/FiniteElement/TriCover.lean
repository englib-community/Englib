/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.FiniteElement.Tri
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Triangles that do not overlap

A mesh of triangles describes a region: the union of its triangles. Sums of integrals over the
triangles are integrals over that region only if no two triangles overlap. This module gives an
exact check of that, with a proof.

The check: for every pair of triangles, a straight line has one triangle on one side and the
other triangle on the other side (both may touch the line). First a quick test: the boxes around
the two triangles meet at most on an edge (then a vertical or horizontal line separates them).
Otherwise the candidate lines are the lines through the sides of the two triangles.
Two triangles that do not overlap always have such a line among the lines through their
sides; the vertical and horizontal lines only make the check faster.

Then two triangles meet at most on a line, which has no area (`inter_null`), and the integral
over the region is the sum of the integrals over the triangles (`integral_union`).

## Main definitions

* `HyperTri.Mesh.sepOk`: every pair of triangles is separated by a line.
* `HyperTri.Mesh.hangOk`: no corner of a triangle lies inside a side on the edge.
* `HyperTri.Mesh.region`: the union of the triangles.

## Main statements

* `HyperTri.Mesh.inter_null`: **two triangles of the mesh meet on a set of zero area**.
* `HyperTri.Mesh.integral_union`: **the integral over the region is the sum over the
  triangles**.

## Summary

- Contents: triangles that do not overlap
- Results: **if a line separates each pair of triangles, the integral over the region is the sum
  over the triangles**
-/

@[expose] public section

open Set MeasureTheory

namespace Englib

namespace HyperTri

open DivTri PolyTri

namespace Mesh

variable (M : Mesh)

/-- The value at `z` of the affine function `L z = α z.1 + β z.2 + γ`, given as `(α, β, γ)`. -/
def lin (L : ℚ × ℚ × ℚ) (z : ℚ × ℚ) : ℚ := L.1 * z.1 + L.2.1 * z.2 + L.2.2

/-- The line `L = 0` has triangle `k` on the side `L ≥ 0` and triangle `k'` on the side
`L ≤ 0`. -/
def sepBy (L : ℚ × ℚ × ℚ) (k k' : ℕ) : Bool :=
  (L.1 != 0 || L.2.1 != 0) &&
    [0, 1, 2].all (fun i => decide (0 ≤ lin L (M.p k i))) &&
    [0, 1, 2].all (fun i => decide (lin L (M.p k' i) ≤ 0))

/-- The candidate lines through the sides of two triangles: those of `k` (with `k` on the
side `L ≥ 0`) and those of `k'` (with `k'` on the side `L ≤ 0`). -/
def cands (k k' : ℕ) : List (ℚ × ℚ × ℚ) :=
  ([0, 1, 2].flatMap fun i =>
    let P := M.p k i
    let Q := M.p k (nx i)
    [(-(Q.2 - P.2), Q.1 - P.1, (Q.2 - P.2) * P.1 - (Q.1 - P.1) * P.2)]) ++
  ([0, 1, 2].flatMap fun i =>
    let P := M.p k' i
    let Q := M.p k' (nx i)
    [((Q.2 - P.2), -(Q.1 - P.1), -((Q.2 - P.2) * P.1 - (Q.1 - P.1) * P.2))])

/-- The largest `x` of the corners of triangle `k`. -/
def maxX (k : ℕ) : ℚ := max (M.p k 0).1 (max (M.p k 1).1 (M.p k 2).1)

/-- The smallest `x` of the corners of triangle `k`. -/
def minX (k : ℕ) : ℚ := min (M.p k 0).1 (min (M.p k 1).1 (M.p k 2).1)

/-- The largest `y` of the corners of triangle `k`. -/
def maxY (k : ℕ) : ℚ := max (M.p k 0).2 (max (M.p k 1).2 (M.p k 2).2)

/-- The smallest `y` of the corners of triangle `k`. -/
def minY (k : ℕ) : ℚ := min (M.p k 0).2 (min (M.p k 1).2 (M.p k 2).2)

/-- The boxes around triangles `k` and `k'` meet at most on an edge: a quick test that settles
most pairs of triangles far apart. -/
def boxSep (k k' : ℕ) : Bool :=
  decide (M.maxX k ≤ M.minX k') || decide (M.maxX k' ≤ M.minX k) ||
    decide (M.maxY k ≤ M.minY k') || decide (M.maxY k' ≤ M.minY k)

/-- Triangles `k` and `k'` are separated by one of the candidate lines. -/
def sep (k k' : ℕ) : Bool := M.boxSep k k' || (M.cands k k').any fun L => M.sepBy L k k'

/-- **Every pair of triangles is separated by a line**: no two triangles overlap. -/
def sepOk : Bool :=
  (List.range M.n).all fun k => (List.range k).all fun k' => M.sep k k'

/-- Point `Z` lies on the side from `P` to `Q`, strictly between its two ends. -/
def inSide (P Q Z : ℚ × ℚ) : Bool :=
  (Q.1 - P.1) * (Z.2 - P.2) - (Q.2 - P.2) * (Z.1 - P.1) == 0 &&
    decide (0 < (Z.1 - P.1) * (Q.1 - P.1) + (Z.2 - P.2) * (Q.2 - P.2)) &&
    decide ((Z.1 - P.1) * (Q.1 - P.1) + (Z.2 - P.2) * (Q.2 - P.2) <
      (Q.1 - P.1) ^ 2 + (Q.2 - P.2) ^ 2)

/-- **No hanging corner on the edge**: no corner of any triangle lies strictly inside a side that
is not shared (fixed or insulated). Such a corner would mean that the side is in fact partly
shared, and the mesh would describe a cut through the region instead of its edge. -/
def hangOk : Bool :=
  (List.range M.n).all fun k => [0, 1, 2].all fun i => M.kind k i == 0 ||
    (List.range M.n).all fun k' => [0, 1, 2].all fun j =>
      !inSide (M.p k i) (M.p k (nx i)) (M.p k' j)

/-- What `hangOk` says. -/
lemma hangOk_spec (h : M.hangOk = true) {k i k' j : ℕ} (hk : k < M.n) (hi : i < 3)
    (hk' : k' < M.n) (hj : j < 3) (h0 : M.kind k i ≠ 0) :
    inSide (M.p k i) (M.p k (nx i)) (M.p k' j) = false := by
  simp only [hangOk, List.all_eq_true, List.mem_range] at h
  have := h k hk i (by interval_cases i <;> simp)
  simp only [Bool.or_eq_true, beq_iff_eq, h0, false_or, List.all_eq_true, List.mem_range] at this
  simpa using this k' hk' j (by interval_cases j <;> simp)

/-- The region: the union of the triangles. -/
noncomputable def region : Set (ℝ × ℝ) := ⋃ k ∈ Finset.range M.n, M.T k

/-! ### Proofs -/

/-- Area on the plane is a Haar measure (needed to see through `volume = volume.prod volume`). -/
local instance : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) :=
  Measure.prod.instIsAddHaarMeasure _ _

/-- The real affine function. -/
noncomputable def linR (L : ℚ × ℚ × ℚ) (z : ℝ × ℝ) : ℝ := L.1 * z.1 + L.2.1 * z.2 + L.2.2

lemma linR_pt (L : ℚ × ℚ × ℚ) (z : ℚ × ℚ) : linR L (pt z) = (lin L z : ℝ) := by
  simp [linR, lin, pt]

/-- An affine function that is `≥ 0` at the three corners is `≥ 0` on the whole triangle. -/
lemma linR_nonneg_tri {L : ℚ × ℚ × ℚ} {P0 P1 P2 : ℚ × ℚ} (h0 : 0 ≤ lin L P0)
    (h1 : 0 ≤ lin L P1) (h2 : 0 ≤ lin L P2) {z : ℝ × ℝ} (hz : z ∈ tri (pt P0) (pt P1) (pt P2)) :
    0 ≤ linR L z := by
  obtain ⟨q, ⟨hs, ht, hst⟩, rfl⟩ := hz
  have e : linR L (phi (pt P0) (pt P1) (pt P2) q) =
      (1 - q.1 - q.2) * linR L (pt P0) + q.1 * linR L (pt P1) + q.2 * linR L (pt P2) := by
    rw [phi_apply]; simp only [linR, pt]; ring
  rw [e, linR_pt, linR_pt, linR_pt]
  have a0 : (0 : ℝ) ≤ lin L P0 := by exact_mod_cast h0
  have a1 : (0 : ℝ) ≤ lin L P1 := by exact_mod_cast h1
  have a2 : (0 : ℝ) ≤ lin L P2 := by exact_mod_cast h2
  have : (0 : ℝ) ≤ 1 - q.1 - q.2 := by linarith
  positivity

/-- A vertical line has no area. -/
lemma null_vert (c : ℝ) : volume ({c} ×ˢ (univ : Set ℝ)) = 0 := by
  rw [Measure.volume_eq_prod, Measure.prod_prod]; simp

/-- A horizontal line has no area. -/
lemma null_horiz (c : ℝ) : volume ((univ : Set ℝ) ×ˢ {c}) = 0 := by
  rw [Measure.volume_eq_prod, Measure.prod_prod]; simp

/-- **A line has no area**: `{z | α z.1 + β z.2 + γ = 0}` with `α` or `β` not 0. -/
lemma null_line (α β γ : ℝ) (h : α ≠ 0 ∨ β ≠ 0) :
    volume {z : ℝ × ℝ | α * z.1 + β * z.2 + γ = 0} = 0 := by
  rcases h with hα | hβ
  · have hd : LinearMap.det ((L α β 0 1 : ℝ × ℝ →L[ℝ] ℝ × ℝ) : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) ≠ 0 := by
      have := det_L α β 0 1
      rw [ContinuousLinearMap.det] at this
      rw [this]; simpa using hα
    have e : {z : ℝ × ℝ | α * z.1 + β * z.2 + γ = 0} = L α β 0 1 ⁻¹' ({-γ} ×ˢ univ) := by
      ext z; simp [L_apply, eq_neg_iff_add_eq_zero]
    rw [e, Measure.addHaar_preimage_continuousLinearMap _ hd, null_vert, mul_zero]
  · have hd : LinearMap.det ((L 1 0 α β : ℝ × ℝ →L[ℝ] ℝ × ℝ) : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) ≠ 0 := by
      have := det_L 1 0 α β
      rw [ContinuousLinearMap.det] at this
      rw [this]; simpa using hβ
    have e : {z : ℝ × ℝ | α * z.1 + β * z.2 + γ = 0} = L 1 0 α β ⁻¹' (univ ×ˢ {-γ}) := by
      ext z; simp [L_apply, eq_neg_iff_add_eq_zero]
    rw [e, Measure.addHaar_preimage_continuousLinearMap _ hd, null_horiz, mul_zero]

lemma all3 {P : ℕ → Prop} [DecidablePred P] (h : [0, 1, 2].all (fun i => decide (P i)) = true) :
    P 0 ∧ P 1 ∧ P 2 := by
  simpa using h

/-- The box test, as a separating line: if the largest `x` of `k` is at most the smallest `x`
of `k'`, the vertical line `x = maxX k` separates them. -/
lemma sepBy_maxX {k k' : ℕ} (h : M.maxX k ≤ M.minX k') : M.sepBy (-1, 0, M.maxX k) k k' = true := by
  have a := le_max_left (M.p k 0).1 (max (M.p k 1).1 (M.p k 2).1)
  have b := le_max_left (M.p k 1).1 (M.p k 2).1
  have c := le_max_right (M.p k 1).1 (M.p k 2).1
  have d := le_max_right (M.p k 0).1 (max (M.p k 1).1 (M.p k 2).1)
  have e := min_le_left (M.p k' 0).1 (min (M.p k' 1).1 (M.p k' 2).1)
  have f := min_le_left (M.p k' 1).1 (M.p k' 2).1
  have g := min_le_right (M.p k' 1).1 (M.p k' 2).1
  have i := min_le_right (M.p k' 0).1 (min (M.p k' 1).1 (M.p k' 2).1)
  simp only [maxX, minX] at h ⊢
  simp only [sepBy, lin, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  refine ⟨⟨by simp, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> apply decide_eq_true <;> linarith

/-- The box test along `y`. -/
lemma sepBy_maxY {k k' : ℕ} (h : M.maxY k ≤ M.minY k') : M.sepBy (0, -1, M.maxY k) k k' = true := by
  have a := le_max_left (M.p k 0).2 (max (M.p k 1).2 (M.p k 2).2)
  have b := le_max_left (M.p k 1).2 (M.p k 2).2
  have c := le_max_right (M.p k 1).2 (M.p k 2).2
  have d := le_max_right (M.p k 0).2 (max (M.p k 1).2 (M.p k 2).2)
  have e := min_le_left (M.p k' 0).2 (min (M.p k' 1).2 (M.p k' 2).2)
  have f := min_le_left (M.p k' 1).2 (M.p k' 2).2
  have g := min_le_right (M.p k' 1).2 (M.p k' 2).2
  have i := min_le_right (M.p k' 0).2 (min (M.p k' 1).2 (M.p k' 2).2)
  simp only [maxY, minY] at h ⊢
  simp only [sepBy, lin, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  refine ⟨⟨by simp, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> apply decide_eq_true <;> linarith

/-- If a line separates triangles `k` and `k'`, they meet on a set of zero area. -/
lemma inter_null_of_sepBy {L : ℚ × ℚ × ℚ} {k k' : ℕ} (h : M.sepBy L k k' = true) :
    volume (M.T k ∩ M.T k') = 0 := by
  simp only [sepBy, Bool.and_eq_true] at h
  obtain ⟨⟨hL, hk⟩, hk'⟩ := h
  obtain ⟨a0, a1, a2⟩ := all3 hk
  obtain ⟨b0, b1, b2⟩ := all3 (P := fun i => lin L (M.p k' i) ≤ 0) hk'
  refine measure_mono_null (fun z hz => ?_) (null_line (L.1 : ℝ) (L.2.1 : ℝ) (L.2.2 : ℝ) ?_)
  · have u := linR_nonneg_tri a0 a1 a2 hz.1
    have v := linR_nonneg_tri (L := (-L.1, -L.2.1, -L.2.2)) (P0 := M.p k' 0) (P1 := M.p k' 1)
      (P2 := M.p k' 2) (by simp [lin] at b0 ⊢; linarith) (by simp [lin] at b1 ⊢; linarith)
      (by simp [lin] at b2 ⊢; linarith) hz.2
    simp only [linR] at u v
    push_cast at v
    change (L.1 : ℝ) * z.1 + L.2.1 * z.2 + L.2.2 = 0
    linarith
  · simp only [Bool.or_eq_true, bne_iff_ne, ne_eq] at hL
    rcases hL with h | h
    · left; exact_mod_cast h
    · right; exact_mod_cast h

/-- If triangles `k` and `k'` pass `sep`, they meet on a set of zero area. -/
lemma inter_null_of_sep {k k' : ℕ} (h : M.sep k k' = true) : volume (M.T k ∩ M.T k') = 0 := by
  simp only [sep, Bool.or_eq_true, boxSep, decide_eq_true_eq] at h
  rcases h with (((h | h) | h) | h) | h
  · exact M.inter_null_of_sepBy (M.sepBy_maxX h)
  · rw [inter_comm]; exact M.inter_null_of_sepBy (M.sepBy_maxX h)
  · exact M.inter_null_of_sepBy (M.sepBy_maxY h)
  · rw [inter_comm]; exact M.inter_null_of_sepBy (M.sepBy_maxY h)
  · obtain ⟨L, -, hL⟩ := List.any_eq_true.1 h
    exact M.inter_null_of_sepBy hL

/-- **Two triangles of the mesh meet on a set of zero area**, when `sepOk` holds. -/
theorem inter_null (h : M.sepOk = true) {k k' : ℕ} (hk : k < M.n) (hk' : k' < M.n)
    (hne : k ≠ k') : volume (M.T k ∩ M.T k') = 0 := by
  simp only [sepOk, List.all_eq_true, List.mem_range] at h
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · rw [inter_comm]; exact M.inter_null_of_sep (h k' hk' k hlt)
  · exact M.inter_null_of_sep (h k hk k' hlt)

/-- **The integral over the region is the sum of the integrals over the triangles**, when no
two triangles overlap (`sepOk`), for any `f` integrable on each triangle. -/
theorem integral_union (h : M.sepOk = true) {f : ℝ × ℝ → ℝ}
    (hf : ∀ k < M.n, IntegrableOn f (M.T k)) :
    ∫ z in M.region, f z = ∑ k ∈ Finset.range M.n, ∫ z in M.T k, f z := by
  have key : ∀ m ≤ M.n, ∫ z in ⋃ k ∈ Finset.range m, M.T k, f z =
      ∑ k ∈ Finset.range m, ∫ z in M.T k, f z := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      rw [Finset.sum_range_succ, ← ih (by omega), Finset.range_add_one, Finset.set_biUnion_insert,
        union_comm]
      refine setIntegral_union₀ ?_ (M.T_meas m).nullMeasurableSet ?_ (hf m (by omega))
      · refine AEDisjoint.symm (measure_mono_null (fun z hz => ?_)
          ((measure_biUnion_null_iff (Finset.range m).countable_toSet).2 fun k hk =>
            M.inter_null h (k := m) (k' := k) (by omega)
              (by simp at hk; omega) (by simp at hk; omega)))
        obtain ⟨h2, h1⟩ := hz
        simp only [mem_iUnion] at h1 ⊢
        obtain ⟨k, hk, hz⟩ := h1
        exact ⟨k, hk, h2, hz⟩
      · refine integrableOn_finset_iUnion.2 fun k hk => hf k ?_
        simp at hk; omega
  exact key M.n le_rfl

end Mesh

end HyperTri

end Englib
