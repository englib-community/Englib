/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.NeuralNet.SmoothLine
public import Englib.Core.NeuralNet.SoftmaxLine.Defs

/-!
# Planes below and above the entries of a softmax

Entry `i` of a softmax is `s = 1 / Z` with `Z = Σ_j e^(x_j − x_i)`. It depends on the differences of
the inputs only, and so do the planes of this module. For **any** `t`, `s ≥ 2 t − t² Z`; and if `s`
is in `[L, H]` with `L ≥ 0`, then `s ≤ L + H − L H Z`. Both are linear in `Z`, and each term of `Z`
is an exponential between two lines (`SmoothLine.expAbove`, `SmoothLine.expBelow`). The plane of one
entry takes a time in the length of the row, those of the whole row its square.

## Main statements

* `SoftmaxLine.plane_le`: **the plane lies below `B` times the entry**, for either sign of `B`.

## References

* D. Wei et al., *Convex bounds on the softmax function with applications to robustness
  verification*, AISTATS 2023, arXiv:2303.01713: the bounds through `1 / Z`.

## Tags

softmax, linear relaxation, attention, transformer

## Summary

- Contents: planes below and above the entries of a softmax over a box of inputs
- Results: **the planes hold at every real point of the box**
-/

@[expose] public section

namespace Englib

namespace NeuralNet

namespace SoftmaxLine

open SmoothLine Finset

/-- What an entry says of an input `x`: its interval and the bounds of the exponentials. -/
structure Entry.Holds (p : Entry) (x : ℝ) : Prop where
  /-- Above the lower end. -/
  l : (p.l : ℝ) ≤ x
  /-- Below the upper end. -/
  u : x ≤ p.u
  /-- The bound of `e^l`. -/
  el : Real.exp p.l ≤ p.el
  /-- The bound of `e^u`. -/
  eu : Real.exp p.u ≤ p.eu
  /-- The bound of `e^(−l)`. -/
  nl : Real.exp (-p.l) ≤ p.nl
  /-- The bound of `e^(−u)`. -/
  nu : Real.exp (-p.u) ≤ p.nu
  /-- The lower bound of `e^m`, at least 0. -/
  pm : 0 ≤ (p.pm : ℝ) ∧ (p.pm : ℝ) ≤ Real.exp p.m
  /-- The upper bound of `e^m`. -/
  qm : Real.exp p.m ≤ p.qm
  /-- The lower bound of `e^(−m)`, at least 0. -/
  pn : 0 ≤ (p.pn : ℝ) ∧ (p.pn : ℝ) ≤ Real.exp (-p.m)
  /-- The upper bound of `e^(−m)`. -/
  qn : Real.exp (-p.m) ≤ p.qn

/-- The entry of an interval says something true of its points. -/
lemma entry_holds {l u : ℚ} {x : ℝ} (h1 : (l : ℝ) ≤ x) (h2 : x ≤ u) : (entry l u).Holds x where
  l := h1
  u := h2
  el := le_expUp l
  eu := le_expUp u
  nl := by simpa [entry] using le_expUp (-l)
  nu := by simpa [entry] using le_expUp (-u)
  pm := ⟨expDn_nonneg _, expDn_le _⟩
  qm := le_expUp _
  pn := ⟨expDn_nonneg _, by simpa [entry] using expDn_le (-floorL ((l + u) / 2))⟩
  qn := by simpa [entry] using le_expUp (-floorL ((l + u) / 2))

lemma exp_sub_le {a b P Q : ℝ} (hP : Real.exp a ≤ P) (hQ : Real.exp (-b) ≤ Q) :
    Real.exp (a - b) ≤ P * Q := by
  rw [sub_eq_add_neg, Real.exp_add]
  exact mul_le_mul hP hQ (Real.exp_pos _).le ((Real.exp_pos _).le.trans hP)

/-- The line of `above` is above the exponential of the difference. -/
lemma le_above {i j : Entry} {x y : ℝ} (hi : i.Holds x) (hj : j.Holds y) :
    Real.exp (y - x) ≤ (above i j).1 * (y - x) + (above i j).2 := by
  refine le_expAbove ?_ ?_ ?_ ?_ <;> push_cast
  · exact exp_sub_le hj.el hi.nu
  · exact exp_sub_le hj.eu hi.nl
  · linarith [hi.u, hj.l]
  · linarith [hi.l, hj.u]

/-- The line of `below` is below the exponential of the difference. -/
lemma below_le {i j : Entry} {x y : ℝ} (hi : i.Holds x) (hj : j.Holds y) :
    (below i j).1 * (y - x) + (below i j).2 ≤ Real.exp (y - x) := by
  refine expBelow_le ?_ ?_ ?_ ?_ <;> push_cast
  · rw [sub_eq_add_neg, Real.exp_add]
    exact mul_le_mul hj.pm.2 hi.pn.2 hi.pn.1 (Real.exp_pos _).le
  · exact exp_sub_le hj.qm hi.qn
  · linarith [hi.u, hj.l]
  · linarith [hi.l, hj.u]

lemma range_sum (n : ℕ) (f : ℕ → ℝ) : ((List.range n).map f).sum = ∑ j ∈ range n, f j := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp

/-- The value of the lines `ls` at the vector `v`, for the row from entry `r` and its entry `i`. -/
noncomputable def linesV (ls : List (ℕ × ℚ × ℚ)) (v : Array ℝ) (r i : ℕ) : ℝ :=
  (ls.map fun q => (q.2.1 : ℝ) * (at0 v (r + q.1) - at0 v (r + i)) + q.2.2).sum

/-- What `plane` makes of some lines. -/
lemma make_eq (v : Array ℝ) (r i : ℕ) (c f : ℚ) (ls : List (ℕ × ℚ × ℚ)) :
    ((c - f * (ls.map fun q => q.2.2).sum : ℚ) : ℝ) +
      (((r + i, f * (ls.map fun q => q.2.1).sum) :: ls.map fun q => (r + q.1, -(f * q.2.1))).map
        fun p : ℕ × ℚ => (p.2 : ℝ) * at0 v p.1).sum = c - f * linesV ls v r i := by
  unfold linesV
  induction ls with
  | nil => simp
  | cons q ls ih =>
    simp only [List.map_cons, List.sum_cons] at ih ⊢
    push_cast at ih ⊢
    linarith

/-- The sum of the exponentials is between the lines. -/
lemma rowLines_sum {row : Array Entry} {v : Array ℝ} {r i : ℕ} :
    (∑ j ∈ range row.size, (((if j = i then ((0 : ℚ), (1 : ℚ)) else
        above (row.getD i default) (row.getD j default)).1 : ℝ) *
          (at0 v (r + j) - at0 v (r + i)) + (if j = i then ((0 : ℚ), (1 : ℚ)) else
        above (row.getD i default) (row.getD j default)).2) = linesV (rowLines above row i) v r i) ∧
    (∑ j ∈ range row.size, (((if j = i then ((0 : ℚ), (1 : ℚ)) else
        below (row.getD i default) (row.getD j default)).1 : ℝ) *
          (at0 v (r + j) - at0 v (r + i)) + (if j = i then ((0 : ℚ), (1 : ℚ)) else
        below (row.getD i default) (row.getD j default)).2) =
          linesV (rowLines below row i) v r i) := by
  constructor <;> rw [← range_sum] <;> simp only [linesV, rowLines, List.map_map] <;> rfl

/-- **The plane of a softmax lies below `B` times its entry**, `s` with
`s Σ_j e^(x_j − x_i) = 1`, in `[L, H]`, for the row from entry `r` of the vector `v`. -/
theorem plane_le {row : Array Entry} {v : Array ℝ} {r i : ℕ} (hi : i < row.size)
    (hrow : ∀ j < row.size, (row.getD j default).Holds (at0 v (r + j))) {s : ℝ}
    (hs : s * ∑ j ∈ range row.size, Real.exp (at0 v (r + j) - at0 v (r + i)) = 1)
    {B L H : ℚ} (hL : (L : ℝ) ≤ s) (hH : s ≤ H) :
    ((plane row r i B L H).1 : ℝ) +
      ((plane row r i B L H).2.map fun p => (p.2 : ℝ) * at0 v p.1).sum ≤ B * s := by
  set Z := ∑ j ∈ range row.size, Real.exp (at0 v (r + j) - at0 v (r + i)) with hZ
  have hZ0 : 0 < Z := sum_pos (fun j _ => Real.exp_pos _) ⟨i, mem_range.2 hi⟩
  have hs0 : 0 < s := by
    by_contra h
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) hZ0.le
    linarith
  obtain ⟨r1, r2⟩ := rowLines_sum (row := row) (v := v) (r := r) (i := i)
  unfold plane
  dsimp only
  split_ifs with hB
  · rw [make_eq]
    have hB' : (0 : ℝ) ≤ B := by exact_mod_cast hB
    have hU : Z ≤ linesV (rowLines above row i) v r i := by
      rw [← r1]
      refine sum_le_sum fun j hj => ?_
      by_cases hji : j = i
      · subst hji; simp
      · rw [ite_eq_right hji]
        exact le_above (hrow i hi) (hrow j (mem_range.1 hj))
    generalize floorL (1 / middleSum row i (rowLines above row i)) = t
    -- `s − 2 t + t² Z = Z (s − t)²`
    have h1 : 2 * (t : ℝ) - t * t * Z ≤ s := by
      have h2 : 0 ≤ Z * (s - t) ^ 2 := by positivity
      have h3 : Z * (s - t) ^ 2 = (s * Z) * s - 2 * t * (s * Z) + t * t * Z := by ring
      rw [h3, hs] at h2; linarith
    have h4 : (B : ℝ) * (t * t) * Z ≤ B * (t * t) * linesV (rowLines above row i) v r i :=
      mul_le_mul_of_nonneg_left hU (mul_nonneg hB' (mul_self_nonneg _))
    have h5 := mul_le_mul_of_nonneg_left h1 hB'
    push_cast
    linarith
  · rw [make_eq]
    have hB' : (B : ℝ) ≤ 0 := by exact_mod_cast (not_le.1 hB).le
    have hW : linesV (rowLines below row i) v r i ≤ Z := by
      rw [← r2]
      refine sum_le_sum fun j hj => ?_
      by_cases hji : j = i
      · subst hji; simp
      · rw [ite_eq_right hji]
        exact below_le (hrow i hi) (hrow j (mem_range.1 hj))
    have hM : (((max 0 L : ℚ)) : ℝ) ≤ s := by push_cast; exact max_le hs0.le hL
    have hM0 : (0 : ℝ) ≤ ((max 0 L : ℚ) : ℝ) := by exact_mod_cast le_max_left _ _
    generalize (max 0 L : ℚ) = M at hM hM0 ⊢
    have hH0 : (0 : ℝ) ≤ H := hs0.le.trans hH
    have h1 : s ≤ M + H - M * H * Z := by
      have h2 : 0 ≤ Z * ((s - M) * (H - s)) :=
        mul_nonneg hZ0.le (mul_nonneg (by linarith) (by linarith))
      have h3 : Z * ((s - M) * (H - s)) = (s * Z) * H - (s * Z) * s - M * H * Z + M * (s * Z) := by
        ring
      rw [h3, hs] at h2; linarith
    have h4 : (B : ℝ) * (M * H) * Z ≤ B * (M * H) * linesV (rowLines below row i) v r i :=
      mul_le_mul_of_nonpos_left hW (mul_nonpos_of_nonpos_of_nonneg hB' (mul_nonneg hM0 hH0))
    have h5 := mul_le_mul_of_nonpos_left h1 hB'
    push_cast
    linarith

end SoftmaxLine

end NeuralNet

end Englib
