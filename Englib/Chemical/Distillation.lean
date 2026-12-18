/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Chemical.Distillation.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Distillation columns

## Main definitions

* `Distillation.vapour`: vapour in equilibrium with a liquid (constant relative volatility).
* `Distillation.IsColumn`: ideal stages of a column; `Distillation.Column.Check`: exact check.

## Main statements

* `Distillation.vapour_mono`, `lt_vapour`: the vapour is richer in the light part.
* `Distillation.IsColumn.eq`: **the stages follow step by step** from the top product.
* `Distillation.Column.ok`: the column has enough stages.

## Implementation notes

Two parts, total condenser, boiling liquid feed, the same flows of vapour and liquid along each half
(McCabe and Thiele), ideal stages. Real stages are less efficient.

## Tags

distillation, McCabe-Thiele, reflux

## Summary

- Contents: distillation columns
- Results: **enough stages**

## Field

ANZSRC 2020 `400409`
-/

@[expose] public section

namespace Englib

namespace Distillation

section Field

variable {K : Type} [Field K]

/-- Vapour in equilibrium with the liquid `x`: relative volatility `α`. -/
def vapour (α x : K) : K := α * x / (1 + (α - 1) * x)

/-- The checker's `vapourQ` (over `ℚ`, in `Defs`) is `vapour`. -/
theorem vapourQ_eq (α x : ℚ) :
    vapourQ α x = vapour α x := rfl

/-- Liquid in equilibrium with the vapour `y`. -/
def liquid (α y : K) : K := y / (α - (α - 1) * y)

/-- The checker's `liquidQ` (over `ℚ`, in `Defs`) is `liquid`. -/
theorem liquidQ_eq (α y : ℚ) :
    liquidQ α y = liquid α y := rfl

/-- They undo each other. -/
theorem liquid_vapour {α x : K} (hα : α ≠ 0) (hx : 1 + (α - 1) * x ≠ 0) :
    liquid α (vapour α x) = x := by
  have e : α - (α - 1) * vapour α x = α / (1 + (α - 1) * x) := by
    rw [vapour, eq_div_iff hx, sub_mul, mul_assoc, div_mul_cancel₀ _ hx]
    ring
  rw [liquid, e, vapour, div_div_div_cancel_right₀ hx, mul_div_cancel_left₀ _ hα]

namespace Data

variable (c : Data K)

/-- Bottom product, by balance: `feed = share top + (1 - share) bottom`. -/
def bottom : K := (c.feed - c.share * c.top) / (1 - c.share)

/-- The checker's `bottomQ` (over `ℚ`, in `Defs`) is `bottom`. -/
theorem bottomQ_eq (c : Data ℚ) :
    bottomQ c = bottom c := rfl

/-- Vapour that rises from the next stage, by balance. -/
def line (k : ℕ) (x : K) : K :=
  if k < c.above then (c.reflux * x + c.top) / (c.reflux + 1)
  else ((c.reflux * c.share + 1) * x - (1 - c.share) * c.bottom) / ((c.reflux + 1) * c.share)

/-- The checker's `lineQ` (over `ℚ`, in `Defs`) is `line`. -/
theorem lineQ_eq (c : Data ℚ) (k : ℕ) (x : ℚ) :
    lineQ c k x = line c k x := by simp only [lineQ, line, Englib.Distillation.Data.bottomQ_eq]

/-- Liquid leaving each stage (0 is the top), step by step. -/
def steps : ℕ → K
  | 0 => liquid c.α c.top
  | k + 1 => liquid c.α (c.line k (steps k))

set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
/-- The checker's `stepsQ` (over `ℚ`, in `Defs`) is `steps`. -/
theorem stepsQ_eq (c : Data ℚ) (a0 : ℕ) :
    stepsQ c a0 = steps c a0 := by
  induction a0 <;>
    simp only [stepsQ, steps, Englib.Distillation.liquidQ_eq, Englib.Distillation.Data.lineQ_eq, *]

end Data

/-- Ideal stages: vapour `y k` and liquid `x k` leave the stage `k` in equilibrium; balances for the
feed as a unit. -/
structure IsColumn (c : Data K) (x y : ℕ → K) : Prop where
  /-- Equilibrium. -/
  equilibrium : ∀ k, y k = vapour c.α (x k)
  /-- The vapour of the first stage is condensed. -/
  condenser : y 0 = c.top
  /-- Balance of the light part above the stage `k`, with the liquid `R d` falling. -/
  above : ∀ k < c.above, (c.reflux + 1) * c.share * y (k + 1) =
    c.reflux * c.share * x k + c.share * c.top
  /-- Balance below, with the feed joining the liquid. -/
  below : ∀ k, c.above ≤ k → (c.reflux + 1) * c.share * y (k + 1) =
    (c.reflux * c.share + 1) * x k - (1 - c.share) * c.bottom
  /-- The liquids are possible. -/
  possible : ∀ k, 1 + (c.α - 1) * x k ≠ 0

/-- **The stages follow step by step** from the top product. -/
theorem IsColumn.eq {c : Data K} {x y : ℕ → K} (h : IsColumn c x y) (hα : c.α ≠ 0)
    (hr : c.reflux + 1 ≠ 0) (hs : c.share ≠ 0) (k : ℕ) : x k = c.steps k := by
  have inv (k : ℕ) : x k = liquid c.α (y k) := by
    rw [h.equilibrium, liquid_vapour hα (h.possible k)]
  induction k with
  | zero => rw [inv, h.condenser, Data.steps]
  | succ k ih =>
    rw [inv, Data.steps, ← ih]
    congr 1
    unfold Data.line
    split_ifs with hk
    · rw [eq_div_iff hr]
      refine mul_left_cancel₀ hs ?_
      linear_combination h.above k hk
    · rw [eq_div_iff (mul_ne_zero hr hs)]
      linear_combination h.below k (not_lt.mp hk)

end Field

section Order

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The vapour is richer in the light part. -/
theorem lt_vapour {α x : K} (hα : 1 < α) (h0 : 0 < x) (h1 : x < 1) : x < vapour α x := by
  have : 0 < (α - 1) * x := mul_pos (by linarith) h0
  rw [vapour, lt_div_iff₀ (by linarith)]
  nlinarith [mul_pos this (sub_pos.mpr h1)]

/-- A richer liquid gives a richer vapour. -/
theorem vapour_mono {α x y : K} (hα : 1 ≤ α) (h0 : 0 ≤ x) (h : x ≤ y) :
    vapour α x ≤ vapour α y := by
  have a : 0 ≤ (α - 1) * x := mul_nonneg (by linarith) h0
  have b : 0 ≤ (α - 1) * y := mul_nonneg (by linarith) (h0.trans h)
  rw [vapour, vapour, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

end Order

namespace Column

variable (c : Column)

/-- The inputs are in their meaning. -/
def Sound : Prop :=
  1 < c.data.α ∧ 0 < c.data.reflux ∧ 0 < c.data.share ∧ c.data.share < 1 ∧
    0 ≤ c.data.bottom ∧ c.data.bottom < c.data.feed ∧ c.data.feed < c.data.top ∧
    c.data.top < 1 ∧ c.data.above < c.stages

/-- The checker's `SoundQ` (over `ℚ`, in `Defs`) is `Sound`. -/
theorem SoundQ_eq :
    SoundQ c = Sound c := by simp only [SoundQ, Sound, Englib.Distillation.Data.bottomQ_eq]

instance decidableSound : Decidable c.Sound := by unfold Sound; infer_instance

/-- Every stage has less of the light part than the one above, and no amount is negative. With too
little reflux this fails: the column cannot work. -/
def Possible : Prop :=
  (∀ k < c.stages - 1, c.data.steps (k + 1) < c.data.steps k) ∧ 0 ≤ c.data.steps (c.stages - 1)

/-- The checker's `PossibleQ` (over `ℚ`, in `Defs`) is `Possible`. -/
theorem PossibleQ_eq :
    PossibleQ c = Possible c :=
  by simp only [PossibleQ, Possible, Englib.Distillation.Data.stepsQ_eq]

instance decidablePossible : Decidable c.Possible := by unfold Possible; infer_instance

/-- **Exact check**: the stages are possible, and the last one is at most as rich as the bottom
product. -/
def Check : Prop := c.Sound ∧ c.Possible ∧ c.data.steps (c.stages - 1) ≤ c.data.bottom

/-- The checker's `CheckQ` (over `ℚ`, in `Defs`) is `Check`. -/
theorem CheckQ_eq :
    CheckQ c = Check c := by
  simp only [CheckQ, Check, Englib.Distillation.Data.bottomQ_eq, Englib.Distillation.Data.stepsQ_eq,
      Englib.Distillation.Column.SoundQ_eq, Englib.Distillation.Column.PossibleQ_eq]

instance decidableCheck : Decidable c.Check := by unfold Check; infer_instance

variable {c}

/-- **The column has enough stages**: the liquid of its last stage is at most as rich in the light
part as the bottom product asks, and each stage is purer than the one above. -/
theorem ok (h : c.Check) {x y : ℕ → ℚ} (hc : IsColumn c.data x y) :
    x (c.stages - 1) ≤ c.data.bottom ∧ ∀ k < c.stages - 1, x (k + 1) < x k := by
  obtain ⟨⟨a, r, s, -⟩, hp, hb⟩ := h
  have e := hc.eq (zero_lt_one.trans a).ne' (by linarith) s.ne'
  refine ⟨(e _).le.trans hb, fun k hk => ?_⟩
  rw [e, e]
  exact hp.1 k hk

end Column

end Distillation

end Englib
