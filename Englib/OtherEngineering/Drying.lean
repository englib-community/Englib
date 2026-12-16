/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.OtherEngineering.Drying.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Grain drying

Grain of mass `m` holds the fraction `w₁` of water (wet basis). Drying it to the fraction `w₂` keeps
the dry matter `m (1 − w₁)` and removes water only.

## Main definitions

* `Drying.dried`: mass after drying, `m (1 − w₁) / (1 − w₂)`.
* `Drying.removed`: water removed, `m − dried`.

## Main statements

* `Drying.dry_matter`: the dry matter is kept.
* `Drying.removed_eq`: **removed water `m (w₁ − w₂) / (1 − w₂)`**.
* `Drying.removed_nonneg`: drying to a lower moisture never adds water.

## Implementation notes

Moisture on the wet basis (water over total mass), as fractions, not percent. No losses of dry
matter (dust, respiration).

## Tags

agricultural engineering, grain drying, moisture content

## Summary

- Contents: grain drying mass balance
- Results: **drying from moisture `w₁` to `w₂` removes `m (w₁ − w₂) / (1 − w₂)` of water**

## Field

ANZSRC 2020 `409901`
-/

@[expose] public section

namespace Englib

namespace Drying

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Mass after drying from moisture `w₁` to `w₂` (wet basis fractions): `m (1 − w₁) / (1 − w₂)`. -/
def dried (m w₁ w₂ : K) : K := m * (1 - w₁) / (1 - w₂)

/-- The checker's `driedQ` (over `ℚ`, in `Defs`) is `dried`. -/
theorem driedQ_eq (m w₁ w₂ : ℚ) :
    driedQ m w₁ w₂ = dried m w₁ w₂ := rfl

/-- Water removed: `m − dried m w₁ w₂`. -/
def removed (m w₁ w₂ : K) : K := m - dried m w₁ w₂

/-- The checker's `removedQ` (over `ℚ`, in `Defs`) is `removed`. -/
theorem removedQ_eq (m w₁ w₂ : ℚ) :
    removedQ m w₁ w₂ = removed m w₁ w₂ := by simp only [removedQ, removed, driedQ_eq]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- **The dry matter is kept**: `dried × (1 − w₂) = m (1 − w₁)`. -/
theorem dry_matter {m w₁ w₂ : K} (h : w₂ ≠ 1) : dried m w₁ w₂ * (1 - w₂) = m * (1 - w₁) := by
  unfold dried
  exact div_mul_cancel₀ _ (sub_ne_zero.mpr (Ne.symm h))

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- **Water removed: `m (w₁ − w₂) / (1 − w₂)`.** -/
theorem removed_eq {m w₁ w₂ : K} (h : w₂ ≠ 1) :
    removed m w₁ w₂ = m * (w₁ - w₂) / (1 - w₂) := by
  unfold removed dried
  have h' : (1 - w₂) ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
  rw [eq_div_iff h', sub_mul, div_mul_cancel₀ _ h']
  ring

/-- Drying to a lower moisture never adds water. -/
theorem removed_nonneg {m w₁ w₂ : K} (hm : 0 ≤ m) (h : w₂ ≤ w₁) (h1 : w₂ < 1) :
    0 ≤ removed m w₁ w₂ := by
  rw [removed_eq h1.ne]
  exact div_nonneg (mul_nonneg hm (sub_nonneg.mpr h)) (sub_nonneg.mpr h1.le)

end Drying

end Englib
