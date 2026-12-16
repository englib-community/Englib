/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Finance.Portfolio.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Two-asset portfolios

Holding the share `w` of an asset with volatility `σ₁` and `1 − w` of one with `σ₂`, correlated
by `ρ`, gives the variance `w² σ₁² + (1 − w)² σ₂² + 2 w (1 − w) ρ σ₁ σ₂`. With `ρ ≤ 1` it is at
most `(w σ₁ + (1 − w) σ₂)²`: diversification never adds risk.

## Main definitions

* `Portfolio.variance`.

## Main statements

* `Portfolio.variance_le`: **diversification never adds risk**.

## Implementation notes

Variance as the measure of risk; fat tails and correlations that rise in a crisis are not in
it.

## Tags

portfolio, variance, correlation, diversification

## Summary

- Contents: variance of a two-asset portfolio
- Results: **diversification never adds risk**

## Field

ANZSRC 2020 `350208`
-/

@[expose] public section

namespace Englib

namespace Portfolio

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Variance of the portfolio: share `w`, volatilities `s₁`, `s₂`, correlation `ρ`. -/
def variance (w s₁ s₂ ρ : K) : K :=
  w ^ 2 * s₁ ^ 2 + (1 - w) ^ 2 * s₂ ^ 2 + 2 * w * (1 - w) * ρ * s₁ * s₂

/-- The checker's `varianceQ` (over `ℚ`, in `Defs`) is `variance`. -/
theorem varianceQ_eq (w s₁ s₂ ρ : ℚ) :
    varianceQ w s₁ s₂ ρ = variance w s₁ s₂ ρ := rfl

/-- **Diversification never adds risk**: the variance is at most that of the weighted
volatility. -/
theorem variance_le {w s₁ s₂ ρ : K} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (h1 : 0 ≤ s₁) (h2 : 0 ≤ s₂)
    (hρ : ρ ≤ 1) : variance w s₁ s₂ ρ ≤ (w * s₁ + (1 - w) * s₂) ^ 2 := by
  unfold variance
  have : 0 ≤ 2 * w * (1 - w) * s₁ * s₂ * (1 - ρ) := by
    have := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : K) ≤ 2)
      hw0) (by linarith : (0 : K) ≤ 1 - w)) h1) h2) (by linarith : (0 : K) ≤ 1 - ρ)
    exact this
  nlinarith

end Portfolio

end Englib
