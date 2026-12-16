/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.EnvironmentalBiotech.Wetland
public import Englib.Core.Elementary.Exp
public import Englib.EnvironmentalBiotech.Wetland

/-!
# Treatment wetland certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedWetlandOutflow.clean`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert


/-- **The outflow is at most the concentration claimed**, and so for any larger wetland. -/
theorem VerifiedWetlandOutflow.clean (V : VerifiedWetlandOutflow) {A' : ℝ} (h : (V.A : ℝ) ≤ A') :
    Wetland.outflow V.C0 V.k A' V.Q ≤ V.C := by
  have h_V_ok := V.ok
  simp only [WetlandOutflowCheck, Englib.ExpBounds.expHiQ_eq] at h_V_ok
  obtain ⟨hC0, hk, hQ, hle⟩ := h_V_ok
  have e := ExpBounds.le_expHi (-(V.k * V.A / V.Q))
  push_cast at e
  have hC0' : (0 : ℝ) ≤ V.C0 := by exact_mod_cast hC0
  have h2 : ((V.C0 * ExpBounds.expHi (-(V.k * V.A / V.Q)) : ℚ) : ℝ) ≤ (V.C : ℝ) := by
    exact_mod_cast hle
  push_cast at h2
  have h3 : Wetland.outflow V.C0 V.k V.A V.Q ≤ V.C := by
    unfold Wetland.outflow
    exact (mul_le_mul_of_nonneg_left e hC0').trans h2
  exact (Wetland.outflow_anti hC0' (by exact_mod_cast hk) (by exact_mod_cast hQ) h).trans h3

end Englib.Cert
