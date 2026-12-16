/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Aerospace.TrueAirspeed
public import Englib.Core.Elementary.Sqrt
public import Englib.Aerospace.AirData

/-!
# True airspeed certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedTrueAirspeed.tas_le`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert


/-- **The true airspeed is at most the limit**, at this density and in any denser air. -/
theorem VerifiedTrueAirspeed.tas_le (V : VerifiedTrueAirspeed) {ρ : ℝ} (hρ : (V.rho : ℝ) ≤ ρ) :
    AirData.trueAirspeed V.eas V.rho0 ρ ≤ V.vmax := by
  obtain ⟨he, h0, hr, hv, hc⟩ := V.ok
  have he' : (0 : ℝ) ≤ V.eas := by exact_mod_cast he
  have h0' : (0 : ℝ) ≤ V.rho0 := by exact_mod_cast h0
  have hr' : (0 : ℝ) < V.rho := by exact_mod_cast hr
  have hv' : (0 : ℝ) ≤ V.vmax := by exact_mod_cast hv
  have hc' : (V.eas : ℝ) ^ 2 * V.rho0 / V.rho ≤ (V.vmax : ℝ) ^ 2 := by exact_mod_cast hc
  have hd : (V.rho0 : ℝ) / ρ ≤ V.rho0 / V.rho := div_le_div_of_nonneg_left h0' hr' hρ
  unfold AirData.trueAirspeed
  rw [← Real.sqrt_sq he', ← Real.sqrt_mul (sq_nonneg _)]
  refine Real.sqrt_le_iff.2 ⟨hv', ?_⟩
  calc (V.eas : ℝ) ^ 2 * (V.rho0 / ρ) ≤ V.eas ^ 2 * (V.rho0 / V.rho) :=
        mul_le_mul_of_nonneg_left hd (sq_nonneg _)
    _ = V.eas ^ 2 * V.rho0 / V.rho := (mul_div_assoc _ _ _).symm
    _ ≤ V.vmax ^ 2 := hc'

end Englib.Cert
