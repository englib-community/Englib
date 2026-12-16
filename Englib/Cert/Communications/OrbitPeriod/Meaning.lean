/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Communications.OrbitPeriod
public import Englib.Core.Elementary.Trig
public import Englib.Core.Elementary.Sqrt
public import Englib.Communications.Orbit

/-!
# Orbit period certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedOrbitPeriod.period_le`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert


/-- **Every circular orbit of this radius has a period at most the claim.** -/
theorem VerifiedOrbitPeriod.period_le (V : VerifiedOrbitPeriod) {T : ℝ} (hT : 0 ≤ T)
    (h : (V.r : ℝ) ^ 3 = Orbit.radiusCube V.mu T) : T ≤ V.Tmax := by
  obtain ⟨hm, hr, hTm, hc⟩ := V.ok
  have hm' : (0 : ℝ) < V.mu := by exact_mod_cast hm
  have hr' : (0 : ℝ) < V.r := by exact_mod_cast hr
  have hTm' : (0 : ℝ) ≤ V.Tmax := by exact_mod_cast hTm
  have hc' : 4 * (TrigBounds.piHi : ℝ) ^ 2 * V.r ^ 3 / V.mu ≤ (V.Tmax : ℝ) ^ 2 := by
    exact_mod_cast hc
  have hpi := TrigBounds.lt_piHi
  have hpi2 : Real.pi ^ 2 ≤ (TrigBounds.piHi : ℝ) ^ 2 :=
    pow_le_pow_left₀ Real.pi_pos.le hpi.le 2
  unfold Orbit.radiusCube at h
  have hT2 : T ^ 2 = 4 * Real.pi ^ 2 * V.r ^ 3 / V.mu := by
    rw [h]
    field_simp
  have : T ^ 2 ≤ (V.Tmax : ℝ) ^ 2 := by
    rw [hT2]
    refine le_trans ?_ hc'
    gcongr
  exact (pow_le_pow_iff_left₀ hT hTm' two_ne_zero).1 this

end Englib.Cert
