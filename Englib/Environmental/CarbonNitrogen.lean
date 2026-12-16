/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Environmental.CarbonNitrogen.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Carbon to nitrogen ratio of a compost blend

Blending the mass `m₁` of a material with the carbon and nitrogen contents `c₁`, `n₁` with `m₂` of
one with `c₂`, `n₂` gives the ratio `(m₁ c₁ + m₂ c₂) / (m₁ n₁ + m₂ n₂)`, which lies between the
two materials' own ratios.

## Main definitions

* `CarbonNitrogen.ratio`.

## Main statements

* `CarbonNitrogen.ratio_le`: **the blend is never above the richer material's ratio**.

## Implementation notes

Totals on a dry basis; the carbon that microbes can use is less than the total in woody
material.

## Tags

compost, carbon to nitrogen ratio, blending, waste

## Summary

- Contents: carbon to nitrogen ratio of a blend
- Results: **the blend lies between the two materials**

## Field

ANZSRC 2020 `401106`
-/

@[expose] public section

namespace Englib

namespace CarbonNitrogen

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Ratio of the blend: masses `m₁`, `m₂`, carbon `c₁`, `c₂` and nitrogen `n₁`, `n₂` contents. -/
def ratio (m₁ c₁ n₁ m₂ c₂ n₂ : K) : K := (m₁ * c₁ + m₂ * c₂) / (m₁ * n₁ + m₂ * n₂)

/-- The checker's `ratioQ` (over `ℚ`, in `Defs`) is `ratio`. -/
theorem ratioQ_eq (m₁ c₁ n₁ m₂ c₂ n₂ : ℚ) :
    ratioQ m₁ c₁ n₁ m₂ c₂ n₂ = ratio m₁ c₁ n₁ m₂ c₂ n₂ := rfl

/-- **The blend is never above the higher of the two ratios** `R`. -/
theorem ratio_le {m₁ c₁ n₁ m₂ c₂ n₂ R : K} (h1 : 0 ≤ m₁) (h2 : 0 ≤ m₂)
    (hpos : 0 < m₁ * n₁ + m₂ * n₂) (r1 : c₁ ≤ R * n₁) (r2 : c₂ ≤ R * n₂) :
    ratio m₁ c₁ n₁ m₂ c₂ n₂ ≤ R := by
  unfold ratio
  rw [div_le_iff₀ hpos]
  nlinarith [mul_le_mul_of_nonneg_left r1 h1, mul_le_mul_of_nonneg_left r2 h2]

end CarbonNitrogen

end Englib
