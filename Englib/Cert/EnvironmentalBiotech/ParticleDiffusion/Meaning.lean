/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.EnvironmentalBiotech.ParticleDiffusion
public import Englib.Core.Constants
public import Englib.Core.Elementary.Trig
public import Englib.EnvironmentalBiotech.NanoDiffusion

/-!
# Nanoparticle diffusion certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedParticleDiffusion.coeff_ge`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert


/-- **The particle diffuses at least at the rate claimed**, and so does any smaller one. -/
theorem VerifiedParticleDiffusion.coeff_ge (V : VerifiedParticleDiffusion) {s : ℝ} (hs : 0 < s)
    (h : s ≤ V.r) : (V.Dmin : ℝ) ≤ NanoDiffusion.coeff Constants.boltzmann V.T V.eta s := by
  obtain ⟨hT, he, hr, hD, hc⟩ := V.ok
  have hk' : (0 : ℝ) < (Constants.boltzmann : ℝ) := by exact_mod_cast Constants.pos.2.2.2.1
  have hT' : (0 : ℝ) < V.T := by exact_mod_cast hT
  have he' : (0 : ℝ) < V.eta := by exact_mod_cast he
  have hD' : (0 : ℝ) ≤ V.Dmin := by exact_mod_cast hD
  have hc' : 6 * (TrigBounds.piHi : ℝ) * V.eta * V.r * V.Dmin ≤ (Constants.boltzmann : ℝ) * V.T :=
    by exact_mod_cast hc
  have hpi := TrigBounds.lt_piHi
  unfold NanoDiffusion.coeff
  rw [le_div_iff₀ (by positivity)]
  have hp0 := Real.pi_pos
  have a1 : Real.pi * s ≤ (TrigBounds.piHi : ℝ) * V.r :=
    mul_le_mul hpi.le h hs.le (by linarith)
  have a2 := mul_le_mul_of_nonneg_left a1 (by positivity : (0 : ℝ) ≤ 6 * V.eta * V.Dmin)
  nlinarith

end Englib.Cert
