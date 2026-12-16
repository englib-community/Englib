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
* `HyperTri.Mesh.sepFast`, `HyperTri.Mesh.hangFast`: the same two checks as checkers run them,
  on a uniform grid and by sort and sweep (work close to `n` or `n log n` for usual meshes,
  instead of `n²`).
* `HyperTri.Mesh.region`: the union of the triangles.

## Main statements

* `HyperTri.Mesh.sepOk_of_sepFast`, `HyperTri.Mesh.hangOk_of_hangFast`: the fast checks prove
  the all-pairs ones.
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

/-! ### Fast checks: sort and sweep -/

/-- `sep` with the larger index first, so that the order of the two triangles does not
matter. -/
def sepSym (a b : ℕ) : Bool := M.sep (max a b) (min a b)

lemma sepSym_comm (a b : ℕ) : M.sepSym a b = M.sepSym b a := by
  simp [sepSym, max_comm, min_comm]

/-- The cell of a grid of step `h` that holds the coordinate `x`. -/
def cellOf (h x : ℚ) : ℤ := ⌊x / h⌋

/-- The cells of the grid of step `h` that the box around triangle `k` meets. -/
def cellsOf (h : ℚ) (k : ℕ) : List (ℤ × ℤ) :=
  let x0 := cellOf h (M.minX k)
  let y0 := cellOf h (M.minY k)
  (List.range (cellOf h (M.maxX k) - x0 + 1).toNat).flatMap fun (i : ℕ) =>
    (List.range (cellOf h (M.maxY k) - y0 + 1).toNat).map fun (j : ℕ) =>
      (x0 + (i : ℤ), y0 + (j : ℤ))

/-- The order of cells: by column, then by row. -/
def cellLe (e f : (ℤ × ℤ) × ℕ) : Bool := e.1.1 < f.1.1 || (e.1.1 = f.1.1 && e.1.2 ≤ f.1.2)

/-- Every pair (cell, triangle) of the grid of step `h`, sorted by cell. -/
def gridEntries (h : ℚ) : List ((ℤ × ℤ) × ℕ) :=
  ((List.range M.n).flatMap fun k => (M.cellsOf h k).map fun c => (c, k)).mergeSort cellLe

/-- Compare each entry with the later entries of the same cell. -/
def gridSweep : List ((ℤ × ℤ) × ℕ) → Bool
  | [] => true
  | e :: rest => (rest.takeWhile fun f => f.1 == e.1).all (fun f => M.sepSym e.2 f.2) &&
    gridSweep rest

/-- A grid step for the mesh: the average size of the boxes around the triangles, rounded up
to a short fraction (any step above 0 gives the same claim; this one only keeps the work small:
a few cells per triangle, a few triangles per cell). `1` for a mesh of points. -/
def gridStep : ℚ :=
  let s := ∑ k ∈ Finset.range M.n, (M.maxX k - M.minX k + (M.maxY k - M.minY k))
  if 0 < s then upBits (s / (2 * M.n)) else 1

/-- **No two triangles overlap**, checked on a grid of step `h`: only triangles whose boxes meet
a common cell are compared (the others are separated by a vertical or horizontal line). The same
claim as `sepOk` (`sepOk_of_sepGrid`), with work close to proportional to the number of
triangles for usual meshes, instead of its square. -/
def sepGrid (h : ℚ) : Bool := decide (0 < h) && M.gridSweep (M.gridEntries h)

/-- The overlap check as checkers run it: `sepGrid` with step `gridStep`. -/
def sepFast : Bool := M.sepGrid M.gridStep

lemma cellLe_total (e f : (ℤ × ℤ) × ℕ) : (cellLe e f || cellLe f e) = true := by
  simp only [cellLe, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  omega

lemma cellLe_trans (e f g : (ℤ × ℤ) × ℕ) (h1 : cellLe e f = true) (h2 : cellLe f g = true) :
    cellLe e g = true := by
  simp only [cellLe, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at *
  omega

lemma cellLe_squeeze {e f g : (ℤ × ℤ) × ℕ} (h1 : cellLe e f = true)
    (h2 : cellLe f g = true) (h : e.1 = g.1) : f.1 = e.1 := by
  simp only [cellLe, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h1 h2
  have h1' := congrArg Prod.fst h
  have h2' := congrArg Prod.snd h
  ext <;> omega

lemma gridSweep_pairwise : ∀ {L : List ((ℤ × ℤ) × ℕ)}, L.Pairwise (fun e f => cellLe e f) →
    M.gridSweep L = true → L.Pairwise (fun e f => e.1 = f.1 → M.sepSym e.2 f.2 = true)
  | [], _, _ => List.Pairwise.nil
  | e :: rest, hs, h => by
    rw [List.pairwise_cons] at hs ⊢
    simp only [gridSweep, Bool.and_eq_true, List.all_eq_true] at h
    refine ⟨fun f hf hef => ?_, gridSweep_pairwise hs.2 h.2⟩
    by_cases hin : f ∈ rest.takeWhile fun f => f.1 == e.1
    · exact h.1 f hin
    · exfalso
      have hsplit := List.takeWhile_append_dropWhile (p := fun f => f.1 == e.1) (l := rest)
      have hf' : f ∈ rest.dropWhile fun f => f.1 == e.1 := by
        rw [← hsplit, List.mem_append] at hf
        exact hf.resolve_left hin
      obtain ⟨c, t, hct⟩ : ∃ c t, rest.dropWhile (fun f => f.1 == e.1) = c :: t := by
        cases hd : rest.dropWhile (fun f => f.1 == e.1) with
        | nil => rw [hd] at hf'; simp at hf'
        | cons c t => exact ⟨c, t, rfl⟩
      have hc : c.1 ≠ e.1 := by
        have := List.head_dropWhile_not (fun f => f.1 == e.1) (l := rest) (by rw [hct]; simp)
        simpa [hct] using this
      have hec : cellLe e c = true := hs.1 c (by
        rw [← hsplit, hct]; simp)
      have hsorted := hs.2
      rw [← hsplit, hct, List.pairwise_append, List.pairwise_cons] at hsorted
      rw [hct, List.mem_cons] at hf'
      rcases hf' with rfl | hft
      · exact hc hef.symm
      · exact hc (cellLe_squeeze hec (hsorted.2.1.1 f hft) hef)
termination_by L => L.length

lemma mem_cellsOf {h : ℚ} {k : ℕ} {x y : ℚ} (hx0 : M.minX k ≤ x) (hx1 : x ≤ M.maxX k)
    (hy0 : M.minY k ≤ y) (hy1 : y ≤ M.maxY k) (hh : 0 < h) :
    (cellOf h x, cellOf h y) ∈ M.cellsOf h k := by
  have m : ∀ {a b : ℚ}, a ≤ b → cellOf h a ≤ cellOf h b := fun hab =>
    Int.floor_mono (div_le_div_of_nonneg_right hab hh.le)
  have a0 := m hx0
  have a1 := m hx1
  have b0 := m hy0
  have b1 := m hy1
  unfold cellsOf
  refine List.mem_flatMap.2 ⟨(cellOf h x - cellOf h (M.minX k)).toNat, ?_,
    List.mem_map.2 ⟨(cellOf h y - cellOf h (M.minY k)).toNat, ?_, ?_⟩⟩
  · rw [List.mem_range]; omega
  · rw [List.mem_range]; omega
  · simp only [Prod.mk.injEq]; omega

/-- Two triangles whose boxes are not separated meet a common cell. -/
lemma common_cell {h : ℚ} (hh : 0 < h) {k k' : ℕ} (hb : M.boxSep k k' = false) :
    ∃ c, c ∈ M.cellsOf h k ∧ c ∈ M.cellsOf h k' := by
  simp only [boxSep, Bool.or_eq_false_iff, decide_eq_false_iff_not, not_le] at hb
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hb
  have lx : ∀ {k}, M.minX k ≤ M.maxX k := fun {k} => by
    simp only [minX, maxX]; exact (min_le_left _ _).trans (le_max_left _ _)
  have ly : ∀ {k}, M.minY k ≤ M.maxY k := fun {k} => by
    simp only [minY, maxY]; exact (min_le_left _ _).trans (le_max_left _ _)
  refine ⟨(cellOf h (max (M.minX k) (M.minX k')), cellOf h (max (M.minY k) (M.minY k'))),
    M.mem_cellsOf (le_max_left _ _) (max_le lx h1.le) (le_max_left _ _) (max_le ly h3.le) hh,
    M.mem_cellsOf (le_max_right _ _) (max_le h2.le lx) (le_max_right _ _) (max_le h4.le ly) hh⟩

/-- The grid check proves the all-pairs one. -/
theorem sepOk_of_sepGrid {h : ℚ} (hg : M.sepGrid h = true) : M.sepOk = true := by
  simp only [sepGrid, Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨hh, hg⟩ := hg
  have hsorted : (M.gridEntries h).Pairwise (fun e f => cellLe e f) :=
    List.pairwise_mergeSort (le := cellLe) cellLe_trans cellLe_total _
  have hp := M.gridSweep_pairwise hsorted hg
  have : Std.Symm (fun e f : (ℤ × ℤ) × ℕ => e.1 = f.1 → M.sepSym e.2 f.2 = true) :=
    ⟨fun e f h he => by rw [M.sepSym_comm]; exact h he.symm⟩
  simp only [sepOk, List.all_eq_true, List.mem_range]
  intro k hk k' hk'
  cases hb : M.boxSep k k'
  · obtain ⟨c, hc, hc'⟩ := M.common_cell hh hb
    have mem : ∀ j, j < M.n → c ∈ M.cellsOf h j → (c, j) ∈ M.gridEntries h := by
      intro j hj hcj
      simp only [gridEntries, List.mem_mergeSort, List.mem_flatMap, List.mem_range, List.mem_map]
      exact ⟨j, hj, c, hcj, rfl⟩
    have hne : (c, k) ≠ (c, k') := fun he => by
      simp only [Prod.mk.injEq, true_and] at he; omega
    have h1 := hp.forall (mem k hk hc) (mem k' (by omega) hc') hne
    have key : M.sepSym k k' = true := h1 rfl
    simpa [sepSym, max_eq_left (le_of_lt hk'), min_eq_right (le_of_lt hk')] using key
  · simp [sep, hb]

/-- The overlap check that checkers run proves the all-pairs one. -/
theorem sepOk_of_sepFast (h : M.sepFast = true) : M.sepOk = true := M.sepOk_of_sepGrid h

/-- A point strictly inside a side lies within the `x` span of the side. -/
lemma inSide_x {P Q Z : ℚ × ℚ} (h : inSide P Q Z = true) :
    min P.1 Q.1 ≤ Z.1 ∧ Z.1 ≤ max P.1 Q.1 := by
  simp only [inSide, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨hc, hd⟩, hl⟩ := h
  set u1 := Q.1 - P.1
  set u2 := Q.2 - P.2
  set w1 := Z.1 - P.1
  set w2 := Z.2 - P.2
  have hid : (u1 ^ 2 + u2 ^ 2) * w1 = u1 * (w1 * u1 + w2 * u2) := by
    linear_combination (-u2) * hc
  have hN : 0 < u1 ^ 2 + u2 ^ 2 := hd.trans hl
  rcases le_total 0 u1 with hu | hu
  · have h1 : 0 ≤ w1 := by nlinarith
    have h2 : w1 ≤ u1 := by nlinarith
    constructor
    · exact (min_le_left _ _).trans (by simp only [w1] at h1; linarith)
    · exact le_trans (by simp only [w1, u1] at h2; linarith) (le_max_right _ _)
  · have h1 : w1 ≤ 0 := by nlinarith
    have h2 : u1 ≤ w1 := by nlinarith
    constructor
    · exact (min_le_right _ _).trans (by simp only [w1, u1] at h2; linarith)
    · exact le_trans (by simp only [w1] at h1; linarith) (le_max_left _ _)

/-- In a list sorted by `f`, an element left out of the first run where `P (f ·)` holds does
not satisfy `P`, when `P` holds for every value below one that satisfies it. -/
lemma not_of_not_mem_takeWhile {α : Type*} {f : α → ℚ} {P : ℚ → Prop} [DecidablePred P]
    (hP : ∀ x y, P y → x ≤ y → P x) {l : List α} (hs : l.Pairwise (fun a b => f a ≤ f b))
    {Z : α} (hZ : Z ∈ l) (hn : Z ∉ l.takeWhile fun b => decide (P (f b))) : ¬ P (f Z) := by
  have hsplit := List.takeWhile_append_dropWhile (p := fun b => decide (P (f b))) (l := l)
  rw [← hsplit, List.mem_append] at hZ
  have hZ' := hZ.resolve_left hn
  obtain ⟨c, t, hct⟩ : ∃ c t, l.dropWhile (fun b => decide (P (f b))) = c :: t := by
    cases hd : l.dropWhile (fun b => decide (P (f b))) with
    | nil => rw [hd] at hZ'; simp at hZ'
    | cons c t => exact ⟨c, t, rfl⟩
  have hc : ¬ P (f c) := by
    have := List.head_dropWhile_not (fun b => decide (P (f b))) (l := l) (by rw [hct]; simp)
    simpa [hct] using this
  rw [← hsplit, hct, List.pairwise_append, List.pairwise_cons] at hs
  rw [hct, List.mem_cons] at hZ'
  rcases hZ' with rfl | hZt
  · exact hc
  · exact fun hPZ => hc (hP _ _ hPZ (hs.2.1.1 Z hZt))

/-- An element of the first run of a list where `p` holds satisfies `p`. -/
lemma of_mem_takeWhile {α : Type*} {p : α → Bool} :
    ∀ {l : List α} {a : α}, a ∈ l.takeWhile p → p a = true
  | [], _, h => by simp at h
  | x :: xs, a, h => by
    simp only [List.takeWhile] at h
    split at h
    · rcases List.mem_cons.1 h with rfl | h
      · assumption
      · exact of_mem_takeWhile h
    · simp at h

/-- A side on the edge, as its two ends. -/
abbrev Side := (ℚ × ℚ) × (ℚ × ℚ)

/-- The smallest `x` of a side. -/
def sideLo (s : Side) : ℚ := min s.1.1 s.2.1

/-- The largest `x` of a side. -/
def sideHi (s : Side) : ℚ := max s.1.1 s.2.1

/-- The sweep for hanging corners: sides sorted by `sideLo`, corners by `x`. Corners left of
the current side are dropped for good (they are left of every later side too); only the
corners within the `x` span of the side are tested. -/
def hangSweep : List Side → List (ℚ × ℚ) → Bool
  | [], _ => true
  | s :: ss, pts =>
    let pts' := pts.dropWhile fun Z => decide (Z.1 < sideLo s)
    (pts'.takeWhile fun Z => decide (Z.1 ≤ sideHi s)).all (fun Z => !inSide s.1 s.2 Z) &&
      hangSweep ss pts'

lemma hangSweep_spec : ∀ {ss : List Side} {pts : List (ℚ × ℚ)},
    ss.Pairwise (fun s t => sideLo s ≤ sideLo t) → pts.Pairwise (fun Z W => Z.1 ≤ W.1) →
    hangSweep ss pts = true → ∀ s ∈ ss, ∀ Z ∈ pts, inSide s.1 s.2 Z = false
  | [], _, _, _, _ => by simp
  | s :: ss, pts, hss, hpts, h => by
    simp only [hangSweep, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h
    rw [List.pairwise_cons] at hss
    set pts' := pts.dropWhile fun Z => decide (Z.1 < sideLo s)
    have hpts' : pts'.Pairwise (fun Z W => Z.1 ≤ W.1) :=
      hpts.sublist (List.dropWhile_suffix _).sublist
    have ih := hangSweep_spec hss.2 hpts' h.2
    -- A corner dropped before `s` is left of `s` and of every later side.
    have left : ∀ Z ∈ pts, Z ∉ pts' → Z.1 < sideLo s := by
      intro Z hZ hn
      have hsplit := List.takeWhile_append_dropWhile
        (p := fun Z : ℚ × ℚ => decide (Z.1 < sideLo s)) (l := pts)
      rw [← hsplit, List.mem_append] at hZ
      simpa using of_mem_takeWhile (hZ.resolve_right hn)
    have out : ∀ (t : Side) (Z : ℚ × ℚ), (Z.1 < sideLo t ∨ sideHi t < Z.1) →
        inSide t.1 t.2 Z = false := by
      intro t Z hZ
      by_contra hc
      have := inSide_x (Bool.not_eq_false _ ▸ hc)
      simp only [sideLo, sideHi] at hZ
      rcases hZ with hZ | hZ <;> linarith [this.1, this.2]
    intro t ht Z hZ
    rcases List.mem_cons.1 ht with rfl | ht
    · by_cases hin : Z ∈ pts'
      · by_cases hw : Z ∈ pts'.takeWhile fun Z => decide (Z.1 ≤ sideHi t)
        · exact h.1 Z hw
        · exact out t Z (Or.inr (not_le.1 (not_of_not_mem_takeWhile (f := Prod.fst)
            (P := fun x => x ≤ sideHi t) (fun x y hy hxy => hxy.trans hy) hpts' hin hw)))
      · exact out t Z (Or.inl (left Z hZ hin))
    · by_cases hin : Z ∈ pts'
      · exact ih t ht Z hin
      · exact out t Z (Or.inl ((left Z hZ hin).trans_le (hss.1 t ht)))
termination_by ss => ss.length

/-- The sides on the edge (fixed or insulated). -/
def edgeSides : List Side :=
  (List.range M.n).flatMap fun k =>
    ([0, 1, 2].filter fun i => M.kind k i != 0).map fun i => (M.p k i, M.p k (nx i))

/-- The corners of all triangles. -/
def corners : List (ℚ × ℚ) := (List.range M.n).flatMap fun k => [0, 1, 2].map (M.p k)

/-- **No hanging corner on the edge**, checked by sort and sweep: the same claim as `hangOk`
(`hangOk_of_hangFast`), testing each side only against the corners within its `x` span. -/
def hangFast : Bool :=
  hangSweep (M.edgeSides.mergeSort fun s t => decide (sideLo s ≤ sideLo t))
    (M.corners.mergeSort fun Z W => decide (Z.1 ≤ W.1))

/-- The fast check proves the all-pairs one. -/
theorem hangOk_of_hangFast (h : M.hangFast = true) : M.hangOk = true := by
  have hs := List.pairwise_mergeSort (le := fun s t : Side => decide (sideLo s ≤ sideLo t))
    (fun a b c hab hbc => by simp only [decide_eq_true_eq] at *; exact hab.trans hbc)
    (fun a b => by simpa using le_total _ _) M.edgeSides
  have hp := List.pairwise_mergeSort (le := fun Z W : ℚ × ℚ => decide (Z.1 ≤ W.1))
    (fun a b c hab hbc => by simp only [decide_eq_true_eq] at *; exact hab.trans hbc)
    (fun a b => by simpa using le_total _ _) M.corners
  have key := hangSweep_spec (hs.imp fun h => by simpa using h) (hp.imp fun h => by simpa using h) h
  simp only [hangOk, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true']
  intro k hk i hi
  by_cases h0 : M.kind k i = 0
  · exact Or.inl h0
  right
  intro k' hk' j hj
  apply key (M.p k i, M.p k (nx i)) _ (M.p k' j)
  · simp only [List.mem_mergeSort, corners, List.mem_flatMap, List.mem_range, List.mem_map]
    exact ⟨k', hk', j, hj, rfl⟩
  · simp only [List.mem_mergeSort, edgeSides, List.mem_flatMap, List.mem_range, List.mem_map,
      List.mem_filter, bne_iff_ne, ne_eq]
    exact ⟨k, hk, i, ⟨hi, h0⟩, rfl⟩

end Mesh

end HyperTri

end Englib
