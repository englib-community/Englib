/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Structure.Stability
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Natural frequencies kept out of bands

A structure or machine with stiffness matrix `K` and mass matrix `M` vibrates freely in modes:
`K φ = λ M φ` with `φ ≠ 0`. Each mode has the circular frequency `ω = √λ` and the frequency
`f = √λ / 2π`. A common design rule asks that no natural frequency lies in a band where something
shakes the structure (a motor's speed range, footsteps, waves).

This module proves such claims with exact fractions, without computing a single frequency:

* **Above a frequency**: if `K − σ M` is positive definite, every mode has `λ > σ`, because
  `φᵀ (K − σ M) φ = (λ − σ) φᵀ M φ`.
* **Out of a band** `[a, b]`: take `Z` with `Z M = I` and `B = K Z K − (a + b) K + a b M`. For a
  mode, `φᵀ B φ = (λ − a)(λ − b) φᵀ M φ`. So if `B` and `M` are positive definite, then
  `(λ − a)(λ − b) > 0`: no mode has `λ` in `[a, b]`.

Positive definiteness is shown by an exact `LDLᵀ` factorisation (`Stability.LDLCert`). The
results hold for every real mode, not only for modes a program found.

## Main statements

* `Modes.above`: **if `K − σ M` is positive definite, every mode has `λ > σ`**.
* `Modes.out_of_band`: **if `M` and `K Z K − (a + b) K + a b M` are positive definite and `Z M = I`,
  no mode has `λ` between `a` and `b`**.
* `Modes.freq_out_of_band`, `Modes.freq_above`: the same claims for frequencies in hertz, with
  `π` bounded by `3.141592 < π < 3.141593`.
* `Modes.LDLCert.cast`: an exact factorisation over `ℚ` is one over `ℝ`.

## Summary

- Contents: natural frequencies kept out of bands (resonance)
- Results: **if `M` and `K Z K − (a + b) K + a b M` are positive definite, no mode has `λ` in `[a,
  b]`**
-/

@[expose] public section

open Matrix

namespace Englib

namespace Modes

variable {n : ℕ}

/-- **An exact `LDLᵀ` factorisation over `ℚ` is one over `ℝ`**, so a matrix of fractions shown
positive definite is positive definite for real vectors too. -/
lemma LDLCert.cast {M L : Matrix (Fin n) (Fin n) ℚ} {D : Fin n → ℚ}
    (h : Stability.LDLCert M L D) :
    Stability.LDLCert (M.map (Rat.castHom ℝ)) (L.map (Rat.castHom ℝ)) fun i => (D i : ℝ) := by
  obtain ⟨he, hD, hL, h1⟩ := h
  refine ⟨?_, fun i => show (0 : ℝ) < (D i : ℝ) by exact_mod_cast hD i,
    fun i j hij => by simp [hL i j hij], fun i => by simp [h1 i]⟩
  rw [he, Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map, Matrix.diagonal_map (map_zero _)]
  rfl

/-- In a mode, `φᵀ (K − σ M) φ = (λ − σ) φᵀ M φ`. -/
lemma quad_shift {K M : Matrix (Fin n) (Fin n) ℝ} {lam σ : ℝ} {φ : Fin n → ℝ}
    (he : K *ᵥ φ = lam • (M *ᵥ φ)) :
    quadForm (K - σ • M) φ = (lam - σ) * quadForm M φ := by
  simp only [quadForm, Matrix.sub_mulVec, Matrix.smul_mulVec, he, dotProduct_sub,
    dotProduct_smul, smul_eq_mul]
  ring

/-- **Above a frequency**: if `K − σ M` and `M` are positive definite, every mode has `λ > σ`. -/
theorem above {K M : Matrix (Fin n) (Fin n) ℝ} {σ : ℝ} (hM : Stability.PosDef M)
    (hS : Stability.PosDef (K - σ • M)) {lam : ℝ} {φ : Fin n → ℝ} (hφ : φ ≠ 0)
    (he : K *ᵥ φ = lam • (M *ᵥ φ)) : σ < lam := by
  have h1 := hS φ hφ
  have h2 := hM φ hφ
  rw [quad_shift he] at h1
  nlinarith

/-- In a mode, `φᵀ (K Z K − (a + b) K + a b M) φ = (λ − a)(λ − b) φᵀ M φ` when `Z M = I`. -/
lemma quad_band {K M Z : Matrix (Fin n) (Fin n) ℝ} (hZ : Z * M = 1) {lam a b : ℝ}
    {φ : Fin n → ℝ} (he : K *ᵥ φ = lam • (M *ᵥ φ)) :
    quadForm (K * Z * K - (a + b) • K + (a * b) • M) φ = (lam - a) * (lam - b) * quadForm M φ := by
  have hZM : Z *ᵥ (M *ᵥ φ) = φ := by rw [Matrix.mulVec_mulVec, hZ, Matrix.one_mulVec]
  have h3 : (K * Z * K) *ᵥ φ = (lam * lam) • (M *ᵥ φ) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, he, Matrix.mulVec_smul,
      Matrix.mulVec_smul, hZM, he, smul_smul]
  simp only [quadForm, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, h3, he,
    dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  ring

/-- **Out of a band**: if `M` and `K Z K − (a + b) K + a b M` are positive definite and `Z M = I`,
then every mode has `λ < a` or `λ > b`. -/
theorem out_of_band {K M Z : Matrix (Fin n) (Fin n) ℝ} (hZ : Z * M = 1) {a b : ℝ}
    (hM : Stability.PosDef M) (hB : Stability.PosDef (K * Z * K - (a + b) • K + (a * b) • M))
    {lam : ℝ} {φ : Fin n → ℝ} (hφ : φ ≠ 0) (he : K *ᵥ φ = lam • (M *ᵥ φ)) :
    lam < a ∨ b < lam := by
  have h1 := hB φ hφ
  have h2 := hM φ hφ
  rw [quad_band hZ he] at h1
  have hp : 0 < (lam - a) * (lam - b) := by
    by_contra h
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) h2.le
    linarith
  by_contra h
  rw [not_or, not_lt, not_lt] at h
  nlinarith [h.1, h.2]

/-- The lower bound used for `π`, as a fraction. -/
def piLo : ℚ := 3141592 / 1000000

/-- The upper bound used for `π`, as a fraction. -/
def piHi : ℚ := 3141593 / 1000000

lemma piLo_lt : (piLo : ℝ) < Real.pi := by
  have := Real.pi_gt_d6
  simp only [piLo]
  push_cast
  linarith [show (3.141592 : ℝ) = 3141592 / 1000000 by norm_num]

lemma lt_piHi : Real.pi < (piHi : ℝ) := by
  have := Real.pi_lt_d6
  simp only [piHi]
  push_cast
  linarith [show (3.141593 : ℝ) = 3141593 / 1000000 by norm_num]

/-- The frequency in hertz of a mode with `λ = ω²`. -/
noncomputable def freq (lam : ℝ) : ℝ := Real.sqrt lam / (2 * Real.pi)

lemma lam_eq (lam : ℝ) (h : 0 ≤ lam) : lam = (2 * Real.pi * freq lam) ^ 2 := by
  have hp : 0 < 2 * Real.pi := by positivity
  simp only [freq]
  rw [mul_div_cancel₀ _ hp.ne', Real.sq_sqrt h]

/-- **No mode has its frequency in the band `[fa, fb]` (hertz)** when `λ` is kept out of
`[(2 piLo fa)², (2 piHi fb)²]`, which holds the band's `λ` values. -/
theorem freq_out_of_band {fa fb lam : ℝ} (hfa : 0 ≤ fa) (h0 : 0 ≤ lam)
    (hout : lam < (2 * piLo * fa) ^ 2 ∨ (2 * piHi * fb) ^ 2 < lam) :
    ¬ (fa ≤ freq lam ∧ freq lam ≤ fb) := by
  rintro ⟨h1, h2⟩
  have hf : 0 ≤ freq lam := hfa.trans h1
  rw [lam_eq lam h0] at hout
  have pl := piLo_lt
  have ph := lt_piHi
  have hpl : (0 : ℝ) ≤ piLo := by simp [piLo]; norm_num
  rcases hout with h | h
  · have : 2 * (piLo : ℝ) * fa ≤ 2 * Real.pi * freq lam := by
      have := mul_le_mul (le_of_lt pl) h1 hfa Real.pi_pos.le
      nlinarith
    have := pow_le_pow_left₀ (by positivity) this 2
    linarith
  · have : 2 * Real.pi * freq lam ≤ 2 * (piHi : ℝ) * fb := by
      have := mul_le_mul (le_of_lt ph) h2 hf (by linarith [Real.pi_pos])
      nlinarith
    have := pow_le_pow_left₀ (by positivity) this 2
    linarith

/-- **Every mode with `λ > (2 piHi f₀)²` has a frequency above `f₀`** (hertz). -/
theorem freq_above {f0 lam : ℝ} (h : (2 * piHi * f0) ^ 2 < lam) : f0 < freq lam := by
  have h0 : 0 ≤ lam := le_trans (sq_nonneg _) h.le
  rw [lam_eq lam h0] at h
  have ph := lt_piHi
  by_contra hc
  rw [not_lt] at hc
  have hf : 0 ≤ freq lam := by simp only [freq]; positivity
  have : 2 * Real.pi * freq lam ≤ 2 * (piHi : ℝ) * f0 := by
    have := mul_le_mul (le_of_lt ph) hc hf (by linarith [Real.pi_pos])
    nlinarith
  have := pow_le_pow_left₀ (by positivity) this 2
  linarith

end Modes

end Englib
