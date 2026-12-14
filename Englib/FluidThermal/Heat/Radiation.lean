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
# Heat lost by radiation

A small grey body (emissivity `ε`, area `A`, temperature `T₁`) in large surroundings at `T₂`:
`q = ε σ A (T₁⁴ - T₂⁴)`.

## Main definitions

* `Radiation.net`: the net exchange (W).
* `Radiation.stefanBoltzmann`: deprecated; `σ ≈ 5.670374419 × 10⁻⁸` W/(m² K⁴) (CODATA 2018,
  rounded down). Use the exact `Constants.stefanBoltzmann` and its bounds.

## Main statements

* `Radiation.net_nonneg_iff`: **heat flows from hot to cold**.
* `Radiation.net_factor`: `q = ε σ A (T₁² + T₂²)(T₁ + T₂)(T₁ - T₂)`, the radiation coefficient.

## Implementation notes

Absolute temperatures (K). Grey, diffuse surfaces; the surroundings are much larger than the body.

## Tags

radiation, Stefan–Boltzmann, emissivity

## Summary

- Contents: heat lost by radiation
- Results: **heat flows from hot to cold**: the net exchange is positive exactly when the body is
  hotter

## Field

ANZSRC 2020 `401299`
-/

@[expose] public section

namespace Englib

namespace Radiation

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Stefan–Boltzmann constant, W/(m² K⁴), rounded (CODATA 2018). Deprecated: it is **below** the
exact `σ` (`Constants.codata_lt_stefanBoltzmann`), so an upper bound computed with it can be too
low. Use `Constants.stefanBoltzmann` with `Constants.stefanLo` or `Constants.stefanHi`. -/
@[deprecated "use Constants.stefanBoltzmann and its bounds" (since := "2026-12-14")]
def stefanBoltzmann : ℚ := 5670374419 / 10 ^ 17

/-- Net heat lost by radiation (W). -/
def net (ε σ A T₁ T₂ : K) : K := ε * σ * A * (T₁ ^ 4 - T₂ ^ 4)

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The radiation coefficient. -/
theorem net_factor (ε σ A T₁ T₂ : K) :
    net ε σ A T₁ T₂ = ε * σ * A * ((T₁ ^ 2 + T₂ ^ 2) * (T₁ + T₂)) * (T₁ - T₂) := by
  unfold net
  ring

/-- **Heat flows from hot to cold.** -/
theorem net_nonneg_iff {ε σ A T₁ T₂ : K} (hc : 0 < ε * σ * A) (h1 : 0 ≤ T₁) (h2 : 0 ≤ T₂) :
    0 ≤ net ε σ A T₁ T₂ ↔ T₂ ≤ T₁ := by
  unfold net
  rw [mul_nonneg_iff_of_pos_left hc, sub_nonneg]
  exact pow_le_pow_iff_left₀ h2 h1 (by norm_num)

end Radiation

end Englib
