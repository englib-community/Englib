/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Communications.DiffusionTime
public import Englib.Communications.Diffusion

/-!
# Molecular message time certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedDiffusionTime.time_le`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The message arrives within the time claimed**, over this distance and every shorter one. -/
theorem VerifiedDiffusionTime.time_le (V : VerifiedDiffusionTime) {y : ℚ} (h0 : 0 ≤ y)
    (h : y ≤ |V.x|) : Diffusion.time y V.Dc ≤ V.tmax := by
  refine le_trans ?_ V.ok.2
  unfold Diffusion.time
  have : y ^ 2 ≤ V.x ^ 2 := by
    rw [← sq_abs V.x]
    exact pow_le_pow_left₀ h0 h 2
  exact div_le_div_of_nonneg_right this (by linarith [V.ok.1])

end Englib.Cert
