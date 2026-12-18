/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.FluidThermal.Heat.Insulation
public import Englib.Core.Elementary.Log
public import Englib.FluidThermal.Heat.Conduction
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Pipe insulation certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedInsulation.loss_le`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The pipe loses at most the heat claimed**, per metre. -/
theorem VerifiedInsulation.loss_le (V : VerifiedInsulation) :
    Conduction.lossPerLength V.k V.t V.a V.r V.ΔT ≤ V.q := by
  obtain ⟨hk, ht, ha, har, hT, hok, hR, hq⟩ := V.ok
  rw [LogBounds.OkQ_eq, LogBounds.chooseQ_eq] at hok
  have hl := (LogBounds.mem hok insulationTerms).1
  have hr : (0 : ℚ) < V.r := ha.trans_le har
  -- the resistance is at least its lower bound
  have hres : ((resistanceLo V.k V.t V.a V.r : ℚ) : ℝ) ≤ Conduction.insulation V.k V.t V.a V.r := by
    simp only [resistanceLo, Conduction.insulation, LogBounds.loQ_eq, LogBounds.chooseQ_eq]
    push_cast
    have hk' : (0 : ℝ) < V.k := by exact_mod_cast hk
    have := div_le_div_of_nonneg_right hl hk'.le
    push_cast at this
    linarith
  have hR' : (0 : ℝ) < (resistanceLo V.k V.t V.a V.r : ℚ) := by exact_mod_cast hR
  have hT' : (0 : ℝ) ≤ V.ΔT := by exact_mod_cast hT
  have hpi : Real.pi ≤ (insulationPiHi : ℝ) := by
    have := Real.pi_lt_d6
    simp only [insulationPiHi]
    push_cast
    linarith
  have hq' : ((lossHi V.k V.t V.a V.r V.ΔT : ℚ) : ℝ) ≤ V.q := by exact_mod_cast hq
  simp only [lossHi] at hq'
  push_cast at hq'
  unfold Conduction.lossPerLength
  refine le_trans ?_ hq'
  have hnum : 2 * Real.pi * V.ΔT ≤ 2 * (insulationPiHi : ℝ) * V.ΔT := by nlinarith
  calc 2 * Real.pi * V.ΔT / Conduction.insulation V.k V.t V.a V.r
      ≤ 2 * Real.pi * V.ΔT / ((resistanceLo V.k V.t V.a V.r : ℚ) : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hR' hres
    _ ≤ 2 * (insulationPiHi : ℝ) * V.ΔT / ((resistanceLo V.k V.t V.a V.r : ℚ) : ℝ) :=
        div_le_div_of_nonneg_right hnum hR'.le

end Englib.Cert
