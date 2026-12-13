/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Field.GeomSum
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
# Life cycle of products

## Main definitions

* `LifeCycle.IsSupply`: what each activity must make, its own needs included.

## Main statements

* `LifeCycle.IsSupply.total_le`: **bound of everything made** for a given demand.
* `LifeCycle.recycle`: **how often material is used** when a share is recycled.

## Implementation notes

Needs proportional to what is made; no change in time.

## Tags

life cycle, input-output, recycling

## Summary

- Contents: life cycle, recycling
- Results: bound of all that is made

## Field

ANZSRC 2020 `401105`
-/

@[expose] public section

open Finset

namespace Englib

namespace LifeCycle

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Amounts `x` made by the activities: `A i j` of `i` is needed to make one `j`, and `d` is the
demand of people. -/
structure IsSupply {n : ℕ} (A : Fin n → Fin n → K) (d x : Fin n → K) : Prop where
  /-- Balance. -/
  balance : ∀ i, x i = ∑ j, A i j * x j + d i
  /-- Nothing negative is made. -/
  nonneg : ∀ i, 0 ≤ x i

/-- **Bound of everything made**: if making one unit needs at most the share `r` in total, all that
is made is at most the demand over `1 - r`. -/
theorem IsSupply.total_le {n : ℕ} {A : Fin n → Fin n → K} {d x : Fin n → K} {r : K}
    (h : IsSupply A d x) (hr : r < 1) (hA : ∀ j, ∑ i, A i j ≤ r) :
    ∑ i, x i ≤ (∑ i, d i) / (1 - r) := by
  rw [le_div_iff₀ (sub_pos.mpr hr)]
  have e : ∑ i, x i = ∑ j, (∑ i, A i j) * x j + ∑ i, d i := by
    conv_lhs => rw [sum_congr rfl fun i _ => h.balance i]
    rw [sum_add_distrib, sum_comm]
    congr 1
    exact sum_congr rfl fun j _ => (sum_mul _ _ _).symm
  have b : ∑ j, (∑ i, A i j) * x j ≤ r * ∑ j, x j := by
    rw [mul_sum]
    exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hA j) (h.nonneg j)
  linarith

/-- **Recycling**: with the share `r` recycled each time, one unit of material is used in total at
most `1 / (1 - r)` times, after any number of rounds. -/
theorem recycle {r : K} (h0 : 0 ≤ r) (h1 : r < 1) (n : ℕ) :
    ∑ k ∈ range n, r ^ k ≤ 1 / (1 - r) := by
  rw [le_div_iff₀ (sub_pos.mpr h1)]
  have := geom_sum_mul r n
  nlinarith [pow_nonneg h0 n]

end LifeCycle

end Englib
