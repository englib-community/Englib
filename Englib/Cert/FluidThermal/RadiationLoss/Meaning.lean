/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.FluidThermal.RadiationLoss
public import Englib.Core.Constants
public import Englib.FluidThermal.Heat.Radiation

/-!
# Radiation loss certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedRadiationLoss.loss_le`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert


/-- **The surface loses at most the claim** with the exact `σ`, at this temperature and any lower
one. -/
theorem VerifiedRadiationLoss.loss_le (V : VerifiedRadiationLoss) {T : ℝ} (h0 : 0 ≤ T)
    (h : T ≤ V.T1) : Radiation.net (V.eps : ℝ) Constants.stefanBoltzmann V.A T V.T2 ≤ V.Qmax := by
  have h_V_ok := V.ok
  simp only [RadiationLossCheck, Englib.Radiation.netQ_eq] at h_V_ok
  obtain ⟨he, hA, -, hlo, hhi⟩ := h_V_ok
  unfold Radiation.net at hlo hhi ⊢
  have he' : (0 : ℝ) ≤ V.eps := by exact_mod_cast he
  have hA' : (0 : ℝ) ≤ V.A := by exact_mod_cast hA
  have hlo' : (V.eps : ℝ) * Constants.stefanLo * V.A * ((V.T1 : ℝ) ^ 4 - (V.T2 : ℝ) ^ 4) ≤ V.Qmax :=
    by exact_mod_cast hlo
  have hhi' : (V.eps : ℝ) * Constants.stefanHi * V.A * ((V.T1 : ℝ) ^ 4 - (V.T2 : ℝ) ^ 4) ≤ V.Qmax :=
    by exact_mod_cast hhi
  have s1 := Constants.stefanLo_lt
  have s2 := Constants.stefanBoltzmann_lt
  have hσ := Constants.stefanBoltzmann_pos
  have h4 : T ^ 4 ≤ (V.T1 : ℝ) ^ 4 := pow_le_pow_left₀ h0 h 4
  have step1 : (V.eps : ℝ) * Constants.stefanBoltzmann * V.A * (T ^ 4 - (V.T2 : ℝ) ^ 4) ≤
      V.eps * Constants.stefanBoltzmann * V.A * ((V.T1 : ℝ) ^ 4 - (V.T2 : ℝ) ^ 4) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  refine step1.trans ?_
  set c := (V.eps : ℝ) * V.A * ((V.T1 : ℝ) ^ 4 - (V.T2 : ℝ) ^ 4)
  have e0 : (V.eps : ℝ) * Constants.stefanBoltzmann * V.A * ((V.T1 : ℝ) ^ 4 - (V.T2 : ℝ) ^ 4) =
      c * Constants.stefanBoltzmann := by ring
  have e1 : (V.eps : ℝ) * Constants.stefanLo * V.A * ((V.T1 : ℝ) ^ 4 - (V.T2 : ℝ) ^ 4) =
      c * Constants.stefanLo := by ring
  have e2 : (V.eps : ℝ) * Constants.stefanHi * V.A * ((V.T1 : ℝ) ^ 4 - (V.T2 : ℝ) ^ 4) =
      c * Constants.stefanHi := by ring
  rw [e0]
  rw [e1] at hlo'
  rw [e2] at hhi'
  rcases le_total 0 c with hc | hc
  · exact (mul_le_mul_of_nonneg_left s2.le hc).trans hhi'
  · exact (mul_le_mul_of_nonpos_left s1.le hc).trans hlo'

end Englib.Cert
