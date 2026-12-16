/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.EnvironmentalBiotech.Screening.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Screening for active compounds

If each sample of a collection (soil microbes, marine extracts) is active with the probability `p`,
independently, `n` samples give at least one hit with the probability `1 - (1 - p)ⁿ`.

## Main definitions

* `Screening.hit`.

## Main statements

* `Screening.hit_mono`: **more samples never lower the chance of a hit**.
* `Screening.hit_le_one`: it is a probability.

## Implementation notes

Independent samples with the same chance.

## Tags

biodiscovery, screening, hit rate, probability

## Summary

- Contents: chance of finding an active compound
- Results: **more samples never lower the chance of a hit**

## Field

ANZSRC 2020 `410301`
-/

@[expose] public section

namespace Englib

namespace Screening

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Chance of at least one hit in `n` samples. -/
def hit (p : K) (n : ℕ) : K := 1 - (1 - p) ^ n

/-- The checker's `hitQ` (over `ℚ`, in `Defs`) is `hit`. -/
theorem hitQ_eq (p : ℚ) (n : ℕ) :
    hitQ p n = hit p n := rfl

/-- **More samples never lower the chance of a hit.** -/
theorem hit_mono {p : K} (h0 : 0 ≤ p) (h1 : p ≤ 1) {n m : ℕ} (h : n ≤ m) : hit p n ≤ hit p m := by
  unfold hit
  have := pow_le_pow_of_le_one (by linarith : (0 : K) ≤ 1 - p) (by linarith) h
  linarith

/-- It is at most 1. -/
theorem hit_le_one {p : K} (h1 : p ≤ 1) (n : ℕ) : hit p n ≤ 1 := by
  unfold hit
  have := pow_nonneg (by linarith : (0 : K) ≤ 1 - p) n
  linarith

end Screening

end Englib
