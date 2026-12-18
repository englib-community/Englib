/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.EnvironmentalBiotech.Compost.Defs
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# C:N ratio of compost

A compost mix holds ingredients of mass `m i` with carbon fraction `c i` and nitrogen fraction
`n i`. Its C:N ratio is `∑ mᵢ cᵢ / ∑ mᵢ nᵢ`. Each ingredient adds `mᵢ (cᵢ − r nᵢ)` to the balance
against a target ratio `r`, which makes the right mix easy to find.

## Main definitions

* `Compost.ratio`: `∑ mᵢ cᵢ / ∑ mᵢ nᵢ`.

## Main statements

* `Compost.le_iff`: **ratio at most `r` exactly when `∑ mᵢ (cᵢ − r nᵢ) ≤ 0`**.
* `Compost.eq_iff`: ratio exactly `r` exactly when the balance is zero.

## Implementation notes

The target ratio is an input (guides often give a range). Total carbon and nitrogen only, not how
easily they break down.

## Tags

composting, carbon to nitrogen ratio, mixing

## Summary

- Contents: C:N ratio of a compost mix
- Results: **a mix has C:N at most `r` exactly when `∑ mᵢ (cᵢ − r nᵢ) ≤ 0`**

## Field

ANZSRC 2020 `410399`
-/

@[expose] public section

namespace Englib

namespace Compost

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

open Finset

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- C:N ratio of a mix: `∑ mᵢ cᵢ / ∑ mᵢ nᵢ`. -/
def ratio {k : ℕ} (m c n : Fin k → K) : K := (∑ i, m i * c i) / ∑ i, m i * n i

/-- The checker's `ratioQ` (over `ℚ`, in `Defs`) is `ratio`. -/
theorem ratioQ_eq {k : ℕ} (m c n : Fin k → ℚ) :
    ratioQ m c n = ratio m c n := by simp only [ratioQ, ratio, Fin.sum_ofFn]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The balance against `r` is `∑ mᵢ cᵢ − r ∑ mᵢ nᵢ`. -/
lemma balance {k : ℕ} (m c n : Fin k → K) (r : K) :
    ∑ i, m i * (c i - r * n i) = ∑ i, m i * c i - r * ∑ i, m i * n i := by
  rw [mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by ring

/-- **The ratio is at most `r` exactly when `∑ mᵢ (cᵢ − r nᵢ) ≤ 0`.** -/
theorem le_iff {k : ℕ} {m c n : Fin k → K} {r : K} (hN : 0 < ∑ i, m i * n i) :
    ratio m c n ≤ r ↔ ∑ i, m i * (c i - r * n i) ≤ 0 := by
  unfold ratio
  rw [balance, div_le_iff₀ hN, sub_nonpos]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The ratio is exactly `r` exactly when the balance is zero. -/
theorem eq_iff {k : ℕ} {m c n : Fin k → K} {r : K} (hN : ∑ i, m i * n i ≠ 0) :
    ratio m c n = r ↔ ∑ i, m i * (c i - r * n i) = 0 := by
  unfold ratio
  rw [balance, div_eq_iff hN, sub_eq_zero]

end Compost

end Englib
