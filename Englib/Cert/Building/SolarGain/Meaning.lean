/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Building.SolarGain
public import Englib.Building.SolarGain

/-!
# Window solar gain certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedSolarGain.within`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert


/-- **The window lets in at most the gain claimed**, and so does any more shaded one. -/
theorem VerifiedSolarGain.within (V : VerifiedSolarGain) {f' : ℚ} (h : f' ≤ V.f) :
    SolarGain.gain f' V.gv V.A V.I ≤ V.Q := by
  have h_V_ok := V.ok
  simp only [SolarGainCheck, Englib.SolarGain.gainQ_eq] at h_V_ok
  obtain ⟨h0, hQ⟩ := h_V_ok
  refine le_trans ?_ hQ
  unfold SolarGain.gain
  have : f' * (V.gv * V.A * V.I) ≤ V.f * (V.gv * V.A * V.I) := mul_le_mul_of_nonneg_right h h0
  linarith [show f' * V.gv * V.A * V.I = f' * (V.gv * V.A * V.I) by ring,
    show V.f * V.gv * V.A * V.I = V.f * (V.gv * V.A * V.I) by ring]

end Englib.Cert
