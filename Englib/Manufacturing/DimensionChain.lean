/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Rat.BigOperators
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-!
# Dimension chains: every feature placed once, and tolerance stack-up

A drawing places the features of a part (faces, hole centres, edges) along one direction with
dimensions: "feature B is 25 ± 0.1 mm from feature A". Two classic drawing errors:
* a **missing** dimension: some feature is not placed at all;
* a **redundant** dimension: a feature is placed twice, so the two ways can disagree (the
  overall length given as well as every step). A redundant dimension may still be shown as a
  *reference* dimension (no tolerance), as long as it adds up.

Then the **stack-up**: how far apart two features can end up when every dimension is anywhere
in its tolerance (worst case).

The model: features `0, 1, …, n − 1` (feature 0 is the datum) and `n − 1` dimensions, where
dimension `i` places feature `i + 1` from a feature placed before it. The checker (or its
reader) numbers the features so; a drawing that cannot be numbered so has a missing or a
redundant dimension.

## Main definitions

* `DimChain.Dim`, `DimChain.Chain`, `Chain.treeOk`: the dimensions and the check of their shape.
* `Chain.Sat v q`: the positions `q` of the features agree with the dimension values `v`.
* `Chain.pos`: the positions computed from the values.
* `Chain.lowGap`, `Chain.highGap`: the worst-case range of the distance between two features.

## Main statements

* `Chain.placed`: **no missing dimension**: the values fix every feature, from the datum.
* `Chain.consistent`: **no redundant dimension**: any values whatsoever can be built (no two
  dimensions can disagree).
* `Chain.reference_closes`: a reference dimension that passes the check adds up.
* `Chain.gap_within`: **worst-case stack-up**: with every dimension within its tolerance, the
  distance between two features lies in `[lowGap, highGap]`.
* `Chain.low_attained`, `Chain.high_attained`: both worst cases can happen (the range is not
  too wide).

## Implementation notes

One direction at a time; features are planes or points along it. Angles, form tolerances,
statistical (root-sum-square) stack-up and the rules of a drawing standard are not modelled
here. Positions and dimension values are any numbers in an ordered field (lengths in one
unit, mm for example).

## Tags

dimensioning, tolerance stack-up, drawing check, redundant dimension, missing dimension

## Summary

- Contents: dimensions on a drawing, tolerance stack-up
- Results: **every feature placed exactly once** (no missing, no redundant dimension); **the worst
  case meets each limit, and can happen**

## Field

ANZSRC 2020 `401402`
-/

@[expose] public section

namespace Englib

namespace DimChain

/-- A dimension between features `a` and `b` along one direction: the position of `b` minus the
position of `a` is `nom` (in one length unit, mm for example), and may differ from it by `lo` to
`hi` (the deviations: `lo ≤ hi`, for example `-1/10` and `1/10`). -/
structure Dim where
  /-- The feature it is measured from. -/
  a : ℕ
  /-- The feature it is measured to. -/
  b : ℕ
  /-- The nominal value. -/
  nom : ℚ
  /-- The lower deviation (added to `nom`). -/
  lo : ℚ
  /-- The upper deviation (added to `nom`). -/
  hi : ℚ

/-- A chain of dimensions along one direction: `n` features, feature 0 is the datum, and
`dim i` (for `i < n − 1`) places feature `i + 1`. -/
structure Chain where
  /-- The number of features. -/
  n : ℕ
  /-- The dimensions. -/
  dim : ℕ → Dim

namespace Chain

variable (C : Chain)

/-- **The shape check**: dimension `i` joins feature `i + 1` to a feature before it (either way
round), and its deviations are in order, `lo ≤ hi`. -/
def treeOk : Bool := (List.range (C.n - 1)).all fun i =>
  (((C.dim i).b == i + 1 && decide ((C.dim i).a < i + 1)) ||
    ((C.dim i).a == i + 1 && decide ((C.dim i).b < i + 1))) && decide ((C.dim i).lo ≤ (C.dim i).hi)

/-- The positions `q` of the features agree with the values `v` of the dimensions:
`q b − q a = v i` for every dimension `i`. -/
def Sat {K : Type*} [CommRing K] (v : ℕ → K) (q : ℕ → K) : Prop :=
  ∀ i < C.n - 1, q (C.dim i).b - q (C.dim i).a = v i

/-- How the position of feature `k` depends on the value of dimension `j`: `+1`, `−1` or `0`
(the signed path from the datum). -/
def coef : ℕ → ℕ → ℤ
  | 0, _ => 0
  | i + 1, j =>
    if (C.dim i).b = i + 1 then
      (if (C.dim i).a < i + 1 then coef (C.dim i).a j else 0) + (if j = i then 1 else 0)
    else
      (if (C.dim i).b < i + 1 then coef (C.dim i).b j else 0) - (if j = i then 1 else 0)
termination_by k => k
decreasing_by all_goals omega

/-- The position of feature `k` from the values `v` of the dimensions (the datum at 0). -/
def pos {K : Type*} [CommRing K] (v : ℕ → K) (k : ℕ) : K :=
  ∑ j ∈ Finset.range (C.n - 1), (C.coef k j : K) * v j

variable {C}

lemma treeOk_spec (h : C.treeOk = true) {i : ℕ} (hi : i < C.n - 1) :
    (((C.dim i).b = i + 1 ∧ (C.dim i).a < i + 1) ∨ ((C.dim i).a = i + 1 ∧ (C.dim i).b < i + 1)) ∧
      (C.dim i).lo ≤ (C.dim i).hi := by
  have := List.all_eq_true.1 h i (List.mem_range.2 hi)
  simpa [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] using this

lemma coef_zero (j : ℕ) : C.coef 0 j = 0 := by rw [coef]

lemma pos_zero {K : Type*} [CommRing K] (v : ℕ → K) : C.pos v 0 = 0 := by
  simp [pos, coef_zero]

lemma sum_ind {K : Type*} [CommRing K] (v : ℕ → K) {i m : ℕ} (hi : i < m) :
    ∑ j ∈ Finset.range m, ((if j = i then (1 : ℤ) else 0 : ℤ) : K) * v j = v i := by
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · intro h; exact absurd (Finset.mem_range.2 hi) h

/-- One step: dimension `i` gives the position of feature `i + 1` from the earlier one. -/
lemma pos_step (h : C.treeOk = true) {K : Type*} [CommRing K] (v : ℕ → K) {i : ℕ}
    (hi : i < C.n - 1) : C.pos v (C.dim i).b - C.pos v (C.dim i).a = v i := by
  rcases (treeOk_spec h hi).1 with ⟨hb, ha⟩ | ⟨ha, hb⟩
  · have e : ∀ j, (C.coef (i + 1) j : K) =
        (C.coef (C.dim i).a j : K) + ((if j = i then (1 : ℤ) else 0 : ℤ) : K) := by
      intro j; rw [coef]; simp [hb, ha]
    rw [hb, pos, pos, ← Finset.sum_sub_distrib]
    simp only [e, add_mul, add_sub_cancel_left]
    exact sum_ind v hi
  · have hb' : (C.dim i).b ≠ i + 1 := by omega
    have e : ∀ j, (C.coef (i + 1) j : K) =
        (C.coef (C.dim i).b j : K) - ((if j = i then (1 : ℤ) else 0 : ℤ) : K) := by
      intro j; rw [coef]; simp [hb', hb]
    rw [ha, pos, pos, ← Finset.sum_sub_distrib]
    simp only [e, sub_mul, sub_sub_cancel]
    exact sum_ind v hi

/-- **No redundant dimension**: if the shape check passes, then for any values `v` of the
dimensions there are positions of the features that agree with all of them (with the datum
at 0). So no dimension repeats what the others already fix: they can never disagree. -/
theorem consistent (h : C.treeOk = true) {K : Type*} [CommRing K] (v : ℕ → K) :
    ∃ q : ℕ → K, q 0 = 0 ∧ C.Sat v q :=
  ⟨C.pos v, pos_zero v, fun _ hi => pos_step h v hi⟩

/-- **No missing dimension**: if the shape check passes, two sets of positions that agree with
the same values of the dimensions and at the datum agree at every feature. So the dimensions
fix every feature. -/
theorem placed (h : C.treeOk = true) {K : Type*} [CommRing K] {v q q' : ℕ → K}
    (hq : C.Sat v q) (hq' : C.Sat v q') (h0 : q 0 = q' 0) : ∀ k < C.n, q k = q' k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    rcases k with _ | i
    · exact h0
    · have hi : i < C.n - 1 := by omega
      have e1 := hq i hi
      have e2 := hq' i hi
      rcases (treeOk_spec h hi).1 with ⟨hb, ha⟩ | ⟨ha, hb⟩
      · rw [hb] at e1 e2
        have := ih _ ha (by omega)
        rw [this] at e1
        linear_combination e1 - e2
      · rw [ha] at e1 e2
        have := ih _ hb (by omega)
        rw [this] at e1
        linear_combination e2 - e1

/-- Any positions that agree with the values are the computed positions plus a shift. -/
lemma eq_pos (h : C.treeOk = true) {K : Type*} [CommRing K] {v q : ℕ → K} (hq : C.Sat v q) :
    ∀ k < C.n, q k = C.pos v k + q 0 := by
  refine placed h hq (fun i hi => ?_) (by simp [pos_zero])
  have := pos_step h v hi
  linear_combination this

/-- The distance between two features, from the values of the dimensions. -/
lemma gap_eq (h : C.treeOk = true) {K : Type*} [CommRing K] {v q : ℕ → K} (hq : C.Sat v q)
    {a b : ℕ} (ha : a < C.n) (hb : b < C.n) :
    q b - q a = ∑ j ∈ Finset.range (C.n - 1), ((C.coef b j - C.coef a j : ℤ) : K) * v j := by
  rw [eq_pos h hq b hb, eq_pos h hq a ha, pos, pos]
  simp only [Int.cast_sub, sub_mul, Finset.sum_sub_distrib]
  ring

/-- **A reference dimension adds up**: if the positions computed from the nominal values put
`b` at `nom` from `a`, then any positions that agree with the nominal values do too. -/
theorem reference_closes (h : C.treeOk = true) {a b : ℕ} (ha : a < C.n) (hb : b < C.n) {nom : ℚ}
    (hc : C.pos (fun i => (C.dim i).nom) b - C.pos (fun i => (C.dim i).nom) a = nom)
    {K : Type*} [Field K] [CharZero K] {q : ℕ → K} (hq : C.Sat (fun i => ((C.dim i).nom : K)) q) :
    q b - q a = nom := by
  rw [gap_eq h hq ha hb, ← hc, gap_eq (K := ℚ) h (fun i hi => pos_step h _ hi) ha hb,
    Rat.cast_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast
  ring

/-- The smallest value of `c · x` for `x` in `[l, h]` (with `l ≤ h`). -/
def lowTerm (c : ℤ) (l h : ℚ) : ℚ := if 0 ≤ c then c * l else c * h

/-- The largest value of `c · x` for `x` in `[l, h]`. -/
def highTerm (c : ℤ) (l h : ℚ) : ℚ := if 0 ≤ c then c * h else c * l

variable (C)

/-- **The smallest distance** from feature `a` to feature `b` (position of `b` minus position
of `a`), with every dimension anywhere in its tolerance. -/
def lowGap (a b : ℕ) : ℚ := ∑ j ∈ Finset.range (C.n - 1),
  lowTerm (C.coef b j - C.coef a j) ((C.dim j).nom + (C.dim j).lo) ((C.dim j).nom + (C.dim j).hi)

/-- **The largest distance** from feature `a` to feature `b`. -/
def highGap (a b : ℕ) : ℚ := ∑ j ∈ Finset.range (C.n - 1),
  highTerm (C.coef b j - C.coef a j) ((C.dim j).nom + (C.dim j).lo) ((C.dim j).nom + (C.dim j).hi)

/-- Every dimension lies within its tolerance: `nom + lo ≤ v i ≤ nom + hi`. -/
def InTol {K : Type*} [Field K] [LinearOrder K] (v : ℕ → K) : Prop :=
  ∀ i < C.n - 1, (((C.dim i).nom + (C.dim i).lo : ℚ) : K) ≤ v i ∧
    v i ≤ (((C.dim i).nom + (C.dim i).hi : ℚ) : K)

variable {C}

lemma term_le {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (c : ℤ) {l h : ℚ}
    {x : K} (hl : (l : K) ≤ x) (hh : x ≤ (h : K)) :
    ((lowTerm c l h : ℚ) : K) ≤ (c : K) * x ∧ (c : K) * x ≤ ((highTerm c l h : ℚ) : K) := by
  unfold lowTerm highTerm
  split_ifs with hc
  · have : (0 : K) ≤ c := by exact_mod_cast hc
    push_cast
    exact ⟨mul_le_mul_of_nonneg_left hl this, mul_le_mul_of_nonneg_left hh this⟩
  · have : (c : K) ≤ 0 := by exact_mod_cast (le_of_lt (not_le.1 hc))
    push_cast
    exact ⟨mul_le_mul_of_nonpos_left hh this, mul_le_mul_of_nonpos_left hl this⟩

/-- **Worst-case stack-up**: if the shape check passes and every dimension lies within its
tolerance, then for any positions that agree with the dimensions, the distance from feature
`a` to feature `b` lies in `[lowGap a b, highGap a b]`. -/
theorem gap_within (h : C.treeOk = true) {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {v q : ℕ → K} (hv : C.InTol v) (hq : C.Sat v q) {a b : ℕ}
    (ha : a < C.n) (hb : b < C.n) :
    ((C.lowGap a b : ℚ) : K) ≤ q b - q a ∧ q b - q a ≤ ((C.highGap a b : ℚ) : K) := by
  rw [gap_eq h hq ha hb, lowGap, highGap]
  push_cast
  constructor
  · refine Finset.sum_le_sum fun j hj => ?_
    have hj' := Finset.mem_range.1 hj
    have := (term_le (C.coef b j - C.coef a j) (hv j hj').1 (hv j hj').2).1
    push_cast at this ⊢
    exact this
  · refine Finset.sum_le_sum fun j hj => ?_
    have hj' := Finset.mem_range.1 hj
    have := (term_le (C.coef b j - C.coef a j) (hv j hj').1 (hv j hj').2).2
    push_cast at this ⊢
    exact this

/-- **The worst case can happen**: if the shape check passes, some values within the tolerances
put `b` exactly `lowGap a b` from `a`. So a limit below `lowGap` can be broken by a part whose
every dimension is within its tolerance. -/
theorem low_attained (h : C.treeOk = true) {a b : ℕ} (ha : a < C.n) (hb : b < C.n) :
    ∃ v q : ℕ → ℚ, C.InTol v ∧ C.Sat v q ∧ q b - q a = C.lowGap a b := by
  set v : ℕ → ℚ := fun j => if 0 ≤ C.coef b j - C.coef a j then (C.dim j).nom + (C.dim j).lo
    else (C.dim j).nom + (C.dim j).hi
  have hS : C.Sat v (C.pos v) := fun i hi => pos_step h v hi
  refine ⟨v, C.pos v, fun i hi => ?_, hS, ?_⟩
  · have := (treeOk_spec h hi).2
    simp only [v, Rat.cast_id]
    split_ifs <;> constructor <;> linarith
  · rw [gap_eq h hS ha hb, lowGap]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [v, lowTerm]
    split_ifs <;> rfl

/-- **The other worst case can happen too**: some values within the tolerances put `b` exactly
`highGap a b` from `a`. -/
theorem high_attained (h : C.treeOk = true) {a b : ℕ} (ha : a < C.n) (hb : b < C.n) :
    ∃ v q : ℕ → ℚ, C.InTol v ∧ C.Sat v q ∧ q b - q a = C.highGap a b := by
  set v : ℕ → ℚ := fun j => if 0 ≤ C.coef b j - C.coef a j then (C.dim j).nom + (C.dim j).hi
    else (C.dim j).nom + (C.dim j).lo
  have hS : C.Sat v (C.pos v) := fun i hi => pos_step h v hi
  refine ⟨v, C.pos v, fun i hi => ?_, hS, ?_⟩
  · have := (treeOk_spec h hi).2
    simp only [v, Rat.cast_id]
    split_ifs <;> constructor <;> linarith
  · rw [gap_eq h hS ha hb, highGap]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [v, highTerm]
    split_ifs <;> rfl

end Chain

end DimChain

end Englib
