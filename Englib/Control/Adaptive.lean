/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Adaptive control: learning unknown parameters while staying bounded

A model-reference adaptive controller (Slotine and Li, chapter 8) tracks a reference model
while its plant has unknown constant parameters `θ*`. With a regressor `φ(t)` (measured
signals) and the parameter estimates `θ̂(t)`, the tracking error `e` obeys

`ė = −a e + b ⟨θ̂ − θ*, φ⟩`,

where `a > 0` is the reference model's rate and `b > 0` the (unknown) input gain, whose sign is
known. The update law `θ̂̇ = −γ e φ` (`γ > 0`) does not need `θ*` or `b`, and makes

`V = e² + (b/γ) |θ̂ − θ*|²`

non-increasing: `V̇ = −2 a e² ≤ 0`. Hence the tracking error and the parameter errors stay
bounded, `|e(t)| ≤ √V(0)`, whatever the true parameters.

## Main statements

* `Adaptive.hasDerivAt_lyapunov`: `V̇ = −2 a e²`.
* `Adaptive.lyapunov_antitone`: `V` is non-increasing.
* `Adaptive.sq_error_le`, `Adaptive.abs_error_le`: `e(t)² ≤ V(s)` for `s ≤ t`.
* `Adaptive.param_error_le`: `|θ̂(t) − θ*|² ≤ (γ/b) V(s)`.

## Implementation notes

Only boundedness is proved. That `e → 0` needs Barbalat's lemma (with a bounded `φ̇`), and that
`θ̂ → θ*` needs a persistently exciting `φ`; neither is proved here. The error equation must
hold exactly: an unmodelled disturbance can make the estimates drift (a projection or a dead
zone is then needed), which this module does not cover.

## References

* J.-J. E. Slotine and W. Li, *Applied nonlinear control*, Prentice Hall, 1991, chapter 8.

## Tags

adaptive control, model reference, MRAC, Lyapunov, parameter estimation

## Summary

- Contents: model-reference adaptive control with unknown constant parameters and the update law
  `θ̂̇ = −γ e φ` (Slotine and Li)
- Results: **`V = e² + (b/γ)|θ̂ − θ*|²` never increases** (`V̇ = −2 a e²`), so the tracking error
  and the parameter errors stay bounded, whatever the true parameters (convergence is not proved)

## Field

ANZSRC 2020 `400705`
-/

@[expose] public section

open Finset

namespace Englib

namespace Adaptive

variable {ι : Type*} [Fintype ι] {e : ℝ → ℝ} {θ φ : ℝ → ι → ℝ} {θs : ι → ℝ} {a b γ : ℝ}

/-- The Lyapunov function `e² + (b/γ) |θ̂ − θ*|²` at time `t`. -/
noncomputable def lyapunov (e : ℝ → ℝ) (θ : ℝ → ι → ℝ) (θs : ι → ℝ) (b γ t : ℝ) : ℝ :=
  e t ^ 2 + b / γ * ∑ i, (θ t i - θs i) ^ 2

/-- **The derivative of the Lyapunov function**: with `ė = −a e + b ⟨θ̂ − θ*, φ⟩` and
`θ̂̇ = −γ e φ` (`γ ≠ 0`), `V̇ = −2 a e²`: the parameter terms cancel. -/
theorem hasDerivAt_lyapunov (hγ : γ ≠ 0)
    (he : ∀ t, HasDerivAt e (-a * e t + b * ∑ i, (θ t i - θs i) * φ t i) t)
    (hθ : ∀ i t, HasDerivAt (fun s => θ s i) (-γ * e t * φ t i) t) (t : ℝ) :
    HasDerivAt (lyapunov e θ θs b γ) (-2 * a * e t ^ 2) t := by
  have h1 := (he t).fun_pow 2
  have h2 := HasDerivAt.fun_sum (u := univ) fun i _ => ((hθ i t).sub_const (θs i)).fun_pow 2
  have h3 := h1.add (h2.const_mul (b / γ))
  refine h3.congr_deriv ?_
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_sum]
  field_simp
  rw [mul_add, mul_sum, add_assoc, ← sum_add_distrib, sum_eq_zero fun i _ => by ring]
  ring

/-- **The Lyapunov function never increases** (`a ≥ 0`, `γ ≠ 0`). -/
theorem lyapunov_antitone (hγ : γ ≠ 0) (ha : 0 ≤ a)
    (he : ∀ t, HasDerivAt e (-a * e t + b * ∑ i, (θ t i - θs i) * φ t i) t)
    (hθ : ∀ i t, HasDerivAt (fun s => θ s i) (-γ * e t * φ t i) t) :
    Antitone (lyapunov e θ θs b γ) :=
  antitone_of_hasDerivAt_nonpos (f' := fun t => -2 * a * e t ^ 2)
    (hasDerivAt_lyapunov hγ he hθ) fun t => by
    change -2 * a * e t ^ 2 ≤ 0
    nlinarith [sq_nonneg (e t)]

/-- **The tracking error stays bounded**: `e(t)² ≤ V(s)` for `s ≤ t` (`b, γ > 0`, `a ≥ 0`). -/
theorem sq_error_le (hb : 0 < b) (hγ : 0 < γ) (ha : 0 ≤ a)
    (he : ∀ t, HasDerivAt e (-a * e t + b * ∑ i, (θ t i - θs i) * φ t i) t)
    (hθ : ∀ i t, HasDerivAt (fun s => θ s i) (-γ * e t * φ t i) t) {s t : ℝ} (hst : s ≤ t) :
    e t ^ 2 ≤ lyapunov e θ θs b γ s := by
  have hV := lyapunov_antitone hγ.ne' ha he hθ hst
  have : 0 ≤ b / γ * ∑ i, (θ t i - θs i) ^ 2 :=
    mul_nonneg (div_pos hb hγ).le (sum_nonneg fun i _ => sq_nonneg _)
  unfold lyapunov at hV ⊢
  linarith

/-- The same as a bound on `|e(t)|`: `|e(t)| ≤ √V(s)`. -/
theorem abs_error_le (hb : 0 < b) (hγ : 0 < γ) (ha : 0 ≤ a)
    (he : ∀ t, HasDerivAt e (-a * e t + b * ∑ i, (θ t i - θs i) * φ t i) t)
    (hθ : ∀ i t, HasDerivAt (fun s => θ s i) (-γ * e t * φ t i) t) {s t : ℝ} (hst : s ≤ t) :
    |e t| ≤ Real.sqrt (lyapunov e θ θs b γ s) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (sq_error_le hb hγ ha he hθ hst)

/-- **The parameter errors stay bounded**: `|θ̂(t) − θ*|² ≤ (γ/b) V(s)` for `s ≤ t`. -/
theorem param_error_le (hb : 0 < b) (hγ : 0 < γ) (ha : 0 ≤ a)
    (he : ∀ t, HasDerivAt e (-a * e t + b * ∑ i, (θ t i - θs i) * φ t i) t)
    (hθ : ∀ i t, HasDerivAt (fun s => θ s i) (-γ * e t * φ t i) t) {s t : ℝ} (hst : s ≤ t) :
    ∑ i, (θ t i - θs i) ^ 2 ≤ γ / b * lyapunov e θ θs b γ s := by
  have hV := lyapunov_antitone hγ.ne' ha he hθ hst
  unfold lyapunov at hV ⊢
  have hq : b / γ * ∑ i, (θ t i - θs i) ^ 2 ≤
      e s ^ 2 + b / γ * ∑ i, (θ s i - θs i) ^ 2 := by nlinarith [sq_nonneg (e t)]
  have hk : 0 < γ / b := div_pos hγ hb
  calc ∑ i, (θ t i - θs i) ^ 2 = γ / b * (b / γ * ∑ i, (θ t i - θs i) ^ 2) := by
        field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hq hk.le

end Adaptive

end Englib
