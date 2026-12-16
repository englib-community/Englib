/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Electronics.AdcResolution
public import Englib.Electronics.Quantizer

/-!
# ADC resolution certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedAdcResolution.step_le`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The step is at most the claim** with these bits and any more, and every reading is within
one step below the input. -/
theorem VerifiedAdcResolution.step_le (V : VerifiedAdcResolution) {c : ℕ} (h : V.b ≤ c) (x : ℚ) :
    Quantizer.lsb V.F c ≤ V.q ∧
      0 ≤ x - Quantizer.code x (Quantizer.lsb V.F V.b) * Quantizer.lsb V.F V.b ∧
      x - Quantizer.code x (Quantizer.lsb V.F V.b) * Quantizer.lsb V.F V.b < V.q := by
  obtain ⟨hF, hq⟩ := V.ok
  have hl : 0 < Quantizer.lsb V.F V.b := by unfold Quantizer.lsb; positivity
  obtain ⟨e0, e1⟩ := Quantizer.error_bounds (V := x) hl
  refine ⟨le_trans ?_ hq, e0, e1.trans_le hq⟩
  unfold Quantizer.lsb
  exact div_le_div_of_nonneg_left hF.le (by positivity) (pow_le_pow_right₀ (by norm_num) h)

end Englib.Cert
