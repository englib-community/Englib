/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Biomedical.BioprintShear
public import Englib.Core.Elementary.Trig
public import Englib.Biomedical.Bioprinting

/-!
# Bioprinting nozzle shear certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedBioprintShear.shear_le`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert


/-- **The cells feel at most the shear claimed.** -/
theorem VerifiedBioprintShear.shear_le (V : VerifiedBioprintShear) :
    Bioprinting.wallShear V.mu V.Q V.r ≤ V.tmax := by
  obtain ⟨hμ, hQ, hr, hle⟩ := V.ok
  have hμ' : (0 : ℝ) ≤ V.mu := by exact_mod_cast hμ
  have hQ' : (0 : ℝ) ≤ V.Q := by exact_mod_cast hQ
  have hr' : (0 : ℝ) < V.r := by exact_mod_cast hr
  have hp := TrigBounds.piLo_lt
  have hpl : (0 : ℝ) < TrigBounds.piLo := by
    have : (0 : ℚ) < TrigBounds.piLo := by norm_num [TrigBounds.piLo]
    exact_mod_cast this
  have hr3 : (0 : ℝ) < (V.r : ℝ) ^ 3 := pow_pos hr' 3
  have key : 4 * (V.mu : ℝ) * V.Q / (Real.pi * V.r ^ 3) ≤
      4 * V.mu * V.Q / ((TrigBounds.piLo : ℝ) * V.r ^ 3) :=
    div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg (by norm_num) hμ') hQ')
      (mul_pos hpl hr3) (mul_le_mul_of_nonneg_right hp.le hr3.le)
  have h2 : ((4 * V.mu * V.Q / (TrigBounds.piLo * V.r ^ 3) : ℚ) : ℝ) ≤ (V.tmax : ℝ) := by
    exact_mod_cast hle
  push_cast at h2
  unfold Bioprinting.wallShear
  linarith

end Englib.Cert
