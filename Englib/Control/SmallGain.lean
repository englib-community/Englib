/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Control.HInfinity

/-!
# Robust stability of a loop: the small-gain theorem

Two systems in a loop, each feeding the other: a plant and its controller, or a nominal model
and its **uncertainty** (the part of the real system that the model leaves out, known only by
a bound on its gain). If the first amplifies energy by at most `γ₁` and the second by at most
`γ₂`, and `γ₁ γ₂ < 1`, a signal that goes round the loop comes back smaller: the loop cannot
build up energy. This is the small-gain theorem, the root of robust control: a model error of
gain at most `1/γ₁` cannot destabilise a loop whose gain is `γ₁`.

Here each gain is proved by a bounded-real certificate (`Englib.Control.HInfinity`), which
gives `Σ_{k<N} |z[k]|² ≤ V(x₀) + γ² Σ_{k<N} |w[k]|²` over every horizon. The loop is
`w₁ = z₂ + r₁`, `w₂ = z₁ + r₂`, with outside inputs `r₁`, `r₂`. The theorems do not need the
loop to be solved: they hold for **every** pair of trajectories that satisfies these equations
(with direct feedthroughs `D₁`, `D₂`, whether the loop has a solution is another question).

## Main statements

* `sum_dot_add_le`: `Σ |a + b|² ≤ (1 + ε) Σ |a|² + (1 + 1/ε) Σ |b|²` for `ε > 0`.
* `small_gain_free`: without outside inputs, `(1 − γ₁²γ₂²) Σ |z₁|² ≤ V₁(x₁₀) + γ₁² V₂(x₂₀)`;
  from rest, the outputs stay zero.
* `small_gain`: with outside inputs, for every `ε > 0` with `q = γ₁²γ₂²(1 + ε)² < 1`,
  `(1 − q) Σ |z₁|² ≤ V₁ + γ₁²(1 + ε) V₂ + γ₁²(1 + 1/ε) Σ |r₁|² + q (1 + 1/ε)/(1 + ε) Σ |r₂|²`:
  **the loop has a finite energy gain**, over every horizon.

## Implementation notes

The bounds are on the output energy, not on the states: a state that no output sees may still
grow (as for `H∞` certificates). The symmetric bound for `Σ |z₂|²` follows by exchanging the
two systems.

## References

* [S. Boyd et al., *Linear matrix inequalities in system and control
  theory*][boyd1994lmi]

## Tags

small-gain theorem, robust stability, unmodelled dynamics, loop gain, H-infinity

## Summary

- Contents: robust stability of a loop of two systems with proved energy gains (a model and its
  unmodelled dynamics)
- Results: **small-gain theorem**: with `γ₁γ₂ < 1`, `(1 − γ₁²γ₂²) Σ |z₁|² ≤ V₁ + γ₁² V₂` (from rest,
  outputs stay zero); with outside inputs, **a finite energy gain** over every horizon

## Field

ANZSRC 2020 `400705`
-/

@[expose] public section

open Matrix Finset

namespace Englib

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- `Σ_{k<N} |a[k] + b[k]|² ≤ (1 + ε) Σ |a[k]|² + (1 + 1/ε) Σ |b[k]|²` for `ε > 0`. -/
theorem sum_dot_add_le {ι : Type} [Fintype ι] (a b : ℕ → ι → K) {ε : K} (hε : 0 < ε) (N : ℕ) :
    ∑ k ∈ range N, (a k + b k) ⬝ᵥ (a k + b k) ≤
      (1 + ε) * ∑ k ∈ range N, a k ⬝ᵥ a k + (1 + 1 / ε) * ∑ k ∈ range N, b k ⬝ᵥ b k := by
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun k _ => ?_
  simp only [dotProduct, mul_sum, ← sum_add_distrib, Pi.add_apply]
  refine sum_le_sum fun i _ => ?_
  have key : (1 + ε) * (a k i * a k i) + (1 + 1 / ε) * (b k i * b k i) -
      (a k i + b k i) * (a k i + b k i) = (ε * a k i - b k i) ^ 2 / ε := by
    field_simp
    ring
  have : 0 ≤ (ε * a k i - b k i) ^ 2 / ε := div_nonneg (sq_nonneg _) hε.le
  linarith

namespace StateSpace

variable {σ₁ σ₂ ι ο : Type} [Fintype σ₁] [Fintype σ₂] [Fintype ι] [Fintype ο]
variable [DecidableEq σ₁] [DecidableEq σ₂] [DecidableEq ι] [DecidableEq ο]

/-- **Small-gain theorem without outside inputs**: in the loop `w₁ = z₂`, `w₂ = z₁`, the output
energy of the first system over every horizon satisfies
`(1 − γ₁²γ₂²) Σ_{k<N} |z₁[k]|² ≤ V₁(x₁₀) + γ₁² V₂(x₂₀)`. -/
theorem small_gain_free {G₁ : StateSpace K σ₁ ι ο} {G₂ : StateSpace K σ₂ ο ι}
    {c₁ : BoundedRealCert σ₁ ι K} {c₂ : BoundedRealCert σ₂ ο K}
    (h₁ : c₁.Valid G₁) (h₂ : c₂.Valid G₂) (hg : 0 ≤ c₁.gamma2) (x₁₀ : σ₁ → K) (x₂₀ : σ₂ → K)
    {w₁ : ℕ → ι → K} {w₂ : ℕ → ο → K}
    (hw₁ : ∀ k, w₁ k = G₂.outputs x₂₀ w₂ k) (hw₂ : ∀ k, w₂ k = G₁.outputs x₁₀ w₁ k) (N : ℕ) :
    (1 - c₁.gamma2 * c₂.gamma2) * ∑ k ∈ range N, G₁.outputs x₁₀ w₁ k ⬝ᵥ G₁.outputs x₁₀ w₁ k ≤
      quadForm c₁.P x₁₀ + c₁.gamma2 * quadForm c₂.P x₂₀ := by
  have e₁ := h₁.energy_le x₁₀ w₁ N
  have e₂ := h₂.energy_le x₂₀ w₂ N
  simp only [← hw₁, ← hw₂] at e₁ e₂ ⊢
  have h3 := mul_le_mul_of_nonneg_left e₂ hg
  have h4 : c₁.gamma2 * (quadForm c₂.P x₂₀ + c₂.gamma2 * ∑ k ∈ range N, w₂ k ⬝ᵥ w₂ k) =
      c₁.gamma2 * quadForm c₂.P x₂₀ + c₁.gamma2 * c₂.gamma2 * ∑ k ∈ range N, w₂ k ⬝ᵥ w₂ k := by
    ring
  linarith

/-- **Small-gain theorem**: in the loop `w₁ = z₂ + r₁`, `w₂ = z₁ + r₂`, for every `ε > 0`,
with `q = γ₁²γ₂²(1 + ε)²`, the output energy of the first system over every horizon satisfies
`(1 − q) Σ |z₁|² ≤ V₁(x₁₀) + γ₁²(1 + ε) V₂(x₂₀) + γ₁²(1 + 1/ε) Σ |r₁|²
  + γ₁²γ₂²(1 + ε)(1 + 1/ε) Σ |r₂|²`.
When `q < 1`, the loop has a finite energy gain from the outside inputs to the outputs. -/
theorem small_gain {G₁ : StateSpace K σ₁ ι ο} {G₂ : StateSpace K σ₂ ο ι}
    {c₁ : BoundedRealCert σ₁ ι K} {c₂ : BoundedRealCert σ₂ ο K}
    (h₁ : c₁.Valid G₁) (h₂ : c₂.Valid G₂) (hg₁ : 0 ≤ c₁.gamma2) (hg₂ : 0 ≤ c₂.gamma2)
    {ε : K} (hε : 0 < ε) (x₁₀ : σ₁ → K) (x₂₀ : σ₂ → K)
    {w₁ r₁ : ℕ → ι → K} {w₂ r₂ : ℕ → ο → K}
    (hw₁ : ∀ k, w₁ k = G₂.outputs x₂₀ w₂ k + r₁ k)
    (hw₂ : ∀ k, w₂ k = G₁.outputs x₁₀ w₁ k + r₂ k) (N : ℕ) :
    (1 - c₁.gamma2 * c₂.gamma2 * (1 + ε) ^ 2) *
        ∑ k ∈ range N, G₁.outputs x₁₀ w₁ k ⬝ᵥ G₁.outputs x₁₀ w₁ k ≤
      quadForm c₁.P x₁₀ + c₁.gamma2 * (1 + ε) * quadForm c₂.P x₂₀ +
        c₁.gamma2 * (1 + 1 / ε) * ∑ k ∈ range N, r₁ k ⬝ᵥ r₁ k +
        c₁.gamma2 * c₂.gamma2 * (1 + ε) * (1 + 1 / ε) * ∑ k ∈ range N, r₂ k ⬝ᵥ r₂ k := by
  set E₁ := ∑ k ∈ range N, G₁.outputs x₁₀ w₁ k ⬝ᵥ G₁.outputs x₁₀ w₁ k
  set E₂ := ∑ k ∈ range N, G₂.outputs x₂₀ w₂ k ⬝ᵥ G₂.outputs x₂₀ w₂ k
  set R₁ := ∑ k ∈ range N, r₁ k ⬝ᵥ r₁ k
  set R₂ := ∑ k ∈ range N, r₂ k ⬝ᵥ r₂ k
  have e₁ := h₁.energy_le x₁₀ w₁ N
  have e₂ := h₂.energy_le x₂₀ w₂ N
  have s₁ : ∑ k ∈ range N, w₁ k ⬝ᵥ w₁ k ≤ (1 + ε) * E₂ + (1 + 1 / ε) * R₁ := by
    simp only [hw₁]; exact sum_dot_add_le _ _ hε N
  have s₂ : ∑ k ∈ range N, w₂ k ⬝ᵥ w₂ k ≤ (1 + ε) * E₁ + (1 + 1 / ε) * R₂ := by
    simp only [hw₂]; exact sum_dot_add_le _ _ hε N
  have hε1 : 0 ≤ 1 + ε := by linarith
  -- E₁ ≤ V₁ + γ₁² ((1 + ε) E₂ + (1 + 1/ε) R₁)
  have a₁ : E₁ ≤ quadForm c₁.P x₁₀ + c₁.gamma2 * ((1 + ε) * E₂ + (1 + 1 / ε) * R₁) :=
    le_trans e₁ (by linarith [mul_le_mul_of_nonneg_left s₁ hg₁])
  -- E₂ ≤ V₂ + γ₂² ((1 + ε) E₁ + (1 + 1/ε) R₂)
  have a₂ : E₂ ≤ quadForm c₂.P x₂₀ + c₂.gamma2 * ((1 + ε) * E₁ + (1 + 1 / ε) * R₂) :=
    le_trans e₂ (by linarith [mul_le_mul_of_nonneg_left s₂ hg₂])
  have a₃ := mul_le_mul_of_nonneg_left a₂ (mul_nonneg hg₁ hε1)
  nlinarith [a₁, a₃]

end StateSpace

end Englib
