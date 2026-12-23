/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Three-point estimates

A task is estimated with an optimistic value `a`, a most likely value `m` and a pessimistic value
`b`. The PERT mean is `(a + 4 m + b) / 6`.

## Main definitions

* `Estimate.modeWeight`: the weight 4 of the most likely value.
* `Estimate.mean`: `(a + 4 m + b) / 6`.

## Main statements

* `Estimate.between`: **`a ≤ mean ≤ b`**.
* `Estimate.mean_add`: the means of tasks in series add up.

## Implementation notes

The weights 1, 4, 1 (divided by 6) are the usual PERT weights (as in the open textbook of
A. Blanchard, *Project Management Basics*, Kirkwood Community College, CC BY 4.0, Section 7.3,
`(O + 4 T + P) / 6`). The
mean of a sum is the sum of the means; the most likely values do not add up that way.

## Tags

estimating, PERT, project planning

## Summary

- Contents: three-point (PERT) estimate
- Results: **the PERT mean lies between the optimistic and pessimistic values, and adds over tasks**

## Field

ANZSRC 2020 `401003`
-/

@[expose] public section

namespace Englib

namespace Estimate

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Weight 4 of the most likely value in the PERT mean. -/
def modeWeight : K := 4

/-- PERT mean `(a + 4 m + b) / 6`. -/
def mean (a m b : K) : K := (a + modeWeight * m + b) / (modeWeight + 2)

/-- **The mean lies between the optimistic and the pessimistic value.** -/
theorem between {a m b : K} (ham : a ≤ m) (hmb : m ≤ b) : a ≤ mean a m b ∧ mean a m b ≤ b := by
  unfold mean modeWeight
  constructor
  · rw [le_div_iff₀ (by norm_num)]
    linarith
  · rw [div_le_iff₀ (by norm_num)]
    linarith

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The means of tasks done one after the other add up. -/
theorem mean_add (a m b a' m' b' : K) :
    mean (a + a') (m + m') (b + b') = mean a m b + mean a' m' b' := by
  unfold mean
  ring

end Estimate

end Englib
