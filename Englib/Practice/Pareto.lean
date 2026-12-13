/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Choosing between designs

## Main definitions

* `Pareto.Dominates`: one design is as good everywhere and better somewhere.

## Main statements

* `Pareto.score_lt`: a better design has a lower weighted score.
* `Pareto.not_dominated`: **the best design for positive weights is never beaten everywhere**.

## Implementation notes

Lower is better for every criterion (cost, mass, risk). Some good compromises are not the best
for any weights.

## Tags

trade-off, Pareto, systems engineering

## Summary

- Contents: choosing between designs
- Results: **best for weights is never beaten everywhere**

## Field

ANZSRC 2020 `401006`
-/

@[expose] public section

open Finset

namespace Englib

namespace Pareto

variable {k : ℕ} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- `a` is as good as `b` for every criterion and better for one (lower is better). -/
def Dominates (a b : Fin k → K) : Prop := (∀ j, a j ≤ b j) ∧ ∃ j, a j < b j

/-- Weighted score of a design. -/
def score (w a : Fin k → K) : K := ∑ j, w j * a j

/-- **A better design has a lower score.** -/
theorem score_lt {w a b : Fin k → K} (hw : ∀ j, 0 < w j) (h : Dominates a b) :
    score w a < score w b := by
  obtain ⟨j, hj⟩ := h.2
  exact sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (h.1 i) (hw i).le)
    ⟨j, mem_univ j, mul_lt_mul_of_pos_left hj (hw j)⟩

/-- **The best design for positive weights is never beaten everywhere.** -/
theorem not_dominated {w x : Fin k → K} {S : Set (Fin k → K)} (hw : ∀ j, 0 < w j)
    (hx : ∀ y ∈ S, score w x ≤ score w y) : ∀ y ∈ S, ¬ Dominates y x :=
  fun y hy h => absurd (hx y hy) (not_le.mpr (score_lt hw h))

end Pareto

end Englib
