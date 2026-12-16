/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.EnvironmentalBiotech.Lagoon.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Treatment lagoon

A well mixed lagoon holds the water for a detention time `τ` (d). A pollutant decays at the first
order rate `k` (1/d). The outflow concentration is `C₀ / (1 + k τ)`.

## Main definitions

* `Lagoon.out`: outflow concentration `C₀ / (1 + k τ)`.

## Main statements

* `Lagoon.meets_iff`: **target met exactly when `τ ≥ (C₀ / Cₜ − 1) / k`**.
* `Lagoon.out_le`: the lagoon never raises the concentration.

## Implementation notes

One completely mixed tank at steady state. Real lagoons are between mixed and plug flow; `k`
depends on temperature and is fitted to data.

## Tags

wastewater, lagoon, first-order decay

## Summary

- Contents: treatment lagoon (one mixed tank)
- Results: **a lagoon meets the target `Cₜ` exactly when the detention time `τ ≥ (C₀ / Cₜ − 1) /
  k`**

## Field

ANZSRC 2020 `410303`
-/

@[expose] public section

namespace Englib

namespace Lagoon

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Outflow concentration `C₀ / (1 + k τ)`: inflow `C₀`, decay rate `k` (1/d), detention `τ` (d). -/
def out (C₀ k τ : K) : K := C₀ / (1 + k * τ)

/-- The checker's `outQ` (over `ℚ`, in `Defs`) is `out`. -/
theorem outQ_eq (C₀ k τ : ℚ) :
    outQ C₀ k τ = out C₀ k τ := rfl

/-- **The target `Ct` is met exactly when `(C₀ / Ct − 1) / k ≤ τ`.** -/
theorem meets_iff {C₀ k τ Ct : K} (hk : 0 < k) (hτ : 0 ≤ τ) (ht : 0 < Ct) :
    out C₀ k τ ≤ Ct ↔ (C₀ / Ct - 1) / k ≤ τ := by
  unfold out
  have h1 : 0 < 1 + k * τ := by
    have := mul_nonneg hk.le hτ
    linarith
  rw [div_le_iff₀ h1, div_le_iff₀ hk, sub_le_iff_le_add, div_le_iff₀ ht,
    show (τ * k + 1) * Ct = Ct * (1 + k * τ) by ring]

/-- The lagoon never raises the concentration. -/
theorem out_le {C₀ k τ : K} (hC : 0 ≤ C₀) (hk : 0 ≤ k) (hτ : 0 ≤ τ) : out C₀ k τ ≤ C₀ := by
  unfold out
  have := mul_nonneg hk hτ
  exact div_le_self hC (by linarith)

end Lagoon

end Englib
