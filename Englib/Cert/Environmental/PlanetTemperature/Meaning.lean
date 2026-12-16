/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Environmental.PlanetTemperature
public import Englib.Core.Constants
public import Englib.Environmental.PlanetBalance

/-!
# Planet temperature certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedPlanetTemperature.temperature_le`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert


/-- **Every balanced temperature is at most the claim**, with the exact `σ`, with this albedo and
any higher one. -/
theorem VerifiedPlanetTemperature.temperature_le (V : VerifiedPlanetTemperature) {a' T : ℝ}
    (ha : (V.a : ℝ) ≤ a') (hT : 0 ≤ T)
    (h : PlanetBalance.Balanced (V.S : ℝ) a' V.eps Constants.stefanBoltzmann T) :
    T ≤ V.Tmax := by
  obtain ⟨hS, he, hTm, hc⟩ := V.ok
  unfold PlanetBalance.Balanced at h
  have hS' : (0 : ℝ) ≤ V.S := by exact_mod_cast hS
  have he' : (0 : ℝ) < V.eps := by exact_mod_cast he
  have hTm' : (0 : ℝ) ≤ V.Tmax := by exact_mod_cast hTm
  have hc' : (V.S : ℝ) * (1 - V.a) / 4 ≤ V.eps * (Constants.stefanLo : ℝ) * (V.Tmax : ℝ) ^ 4 := by
    exact_mod_cast hc
  have hlo := Constants.stefanLo_lt
  have hσ := Constants.stefanBoltzmann_pos
  have h1 : (V.S : ℝ) * (1 - a') / 4 ≤ V.S * (1 - V.a) / 4 := by nlinarith
  have h2 : (V.eps : ℝ) * Constants.stefanLo * (V.Tmax : ℝ) ^ 4 ≤
      V.eps * Constants.stefanBoltzmann * (V.Tmax : ℝ) ^ 4 := by
    have : 0 ≤ (V.eps : ℝ) * (V.Tmax : ℝ) ^ 4 := by positivity
    nlinarith
  have h4 : T ^ 4 ≤ (V.Tmax : ℝ) ^ 4 := by
    have hes : 0 < (V.eps : ℝ) * Constants.stefanBoltzmann := mul_pos he' hσ
    have : (V.eps : ℝ) * Constants.stefanBoltzmann * T ^ 4 ≤
        V.eps * Constants.stefanBoltzmann * (V.Tmax : ℝ) ^ 4 := by linarith
    exact le_of_mul_le_mul_left this hes
  exact (pow_le_pow_iff_left₀ hT hTm' (by norm_num)).1 h4

end Englib.Cert
