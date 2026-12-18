/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Mechanical.Vibration.Frequency
public import Englib.Mechanical.Vibration.Linear

/-!
# Natural-frequency certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedFrequency.bound_le_upper`.
* `Cert.VerifiedFrequency.le_of_mode`.
-/

@[expose] public section

open Englib.Run Englib.Cert Matrix

namespace Englib.Cert

/-- The undamped system of a verified certificate, as Mathlib matrices. -/
abbrev VerifiedFrequency.sys (V : VerifiedFrequency) : LinearVibration (Fin V.n) ℚ :=
  ⟨V.M, 0, V.K⟩

/-- With a trial vector, every Rayleigh lower bound is at most the certified
upper end `μ`; in particular `λ ≤ μ`. -/
theorem VerifiedFrequency.bound_le_upper (V : VerifiedFrequency) {μ : ℚ} (hμ : V.upper = some μ)
    {l : ℚ} (hl : LinearVibration.IsRayleighBound V.sys l) : l ≤ μ := by
  obtain ⟨φ, hφ, rfl⟩ := V.upper_spec μ hμ
  simp only [MatQ.quad_eq] at hφ ⊢
  exact LinearVibration.rayleighBound_le (S := V.sys) hl hφ

/-- Every real mode `K φ = μ M φ`, `φ ≠ 0`, has `μ = ω² ≥ λ`. -/
theorem VerifiedFrequency.le_of_mode (V : VerifiedFrequency) {φ : Fin V.n → ℝ} (hφ : φ ≠ 0)
    {μ : ℝ} (hmode : V.sys.K.map (Rat.cast : ℚ → ℝ) *ᵥ φ =
      μ • (V.sys.M.map (Rat.cast : ℚ → ℝ) *ᵥ φ)) :
    (V.cert.lam : ℝ) ≤ μ :=
  (LinearVibration.FreqCertQ.valid_iff.1 V.valid).map_rat.le_of_mode hφ hmode

end Englib.Cert
