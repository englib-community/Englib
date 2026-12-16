/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.OtherEngineering.Silo
public import Englib.Core.Elementary.Exp
public import Englib.OtherEngineering.Silo

/-!
# Silo pressure certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedSilo.pressure_le`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert


/-- **The pressure is at most the claim**, at every depth from the top down to `z`, for every
pressure that obeys the balance of the model. -/
theorem VerifiedSilo.pressure_le (V : VerifiedSilo) {p : ℝ → ℝ} (hp : Silo.IsFilled V.w V.k p)
    {y : ℝ} (hy : y ≤ V.z) : p y ≤ V.P := by
  have h_V_ok := V.ok
  simp only [SiloCheck, Englib.ExpBounds.expLoQ_eq] at h_V_ok
  obtain ⟨hw, hk, -, h⟩ := h_V_ok
  have hw' : (0 : ℝ) ≤ V.w := by exact_mod_cast hw
  have hk' : (0 : ℝ) < V.k := by exact_mod_cast hk
  have e := ExpBounds.expLo_le (-(V.k * V.z))
  have h' : (V.w : ℝ) / V.k * (1 - ExpBounds.expLo (-(V.k * V.z))) ≤ V.P := by exact_mod_cast h
  rw [hp.eq hk'.ne']
  refine le_trans ?_ h'
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hw' hk'.le)
  have : Real.exp (-(V.k * V.z)) ≤ Real.exp (-(V.k * y)) :=
    Real.exp_le_exp.2 (by nlinarith)
  push_cast at e
  linarith

end Englib.Cert
