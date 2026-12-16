/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.EnvironmentalBiotech.LightDepth
public import Englib.Core.Elementary.Exp
public import Englib.EnvironmentalBiotech.LightDepth

/-!
# Light at depth certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedLightDepth.light_ge`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert


/-- **At least the light claimed reaches the depth**, and every shallower one. -/
theorem VerifiedLightDepth.light_ge (V : VerifiedLightDepth) {y : ℝ} (hy : y ≤ V.z) :
    (V.Ic : ℝ) ≤ LightDepth.light V.I0 V.k y := by
  have h_V_ok := V.ok
  simp only [LightDepthCheck, Englib.ExpBounds.expLoQ_eq] at h_V_ok
  obtain ⟨hI, hk, h⟩ := h_V_ok
  have hI' : (0 : ℝ) ≤ V.I0 := by exact_mod_cast hI
  have hk' : (0 : ℝ) ≤ V.k := by exact_mod_cast hk
  have e := ExpBounds.expLo_le (-(V.k * V.z))
  have h' : (V.Ic : ℝ) ≤ V.I0 * ExpBounds.expLo (-(V.k * V.z)) := by exact_mod_cast h
  refine h'.trans ?_
  unfold LightDepth.light
  refine mul_le_mul_of_nonneg_left (e.trans ?_) hI'
  push_cast
  exact Real.exp_le_exp.2 (by nlinarith)

end Englib.Cert
