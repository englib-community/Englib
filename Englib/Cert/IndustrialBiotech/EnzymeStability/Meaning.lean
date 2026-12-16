/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.IndustrialBiotech.EnzymeStability
public import Englib.Core.Elementary.Exp
public import Englib.IndustrialBiotech.EnzymeStability

/-!
# Enzyme stability certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedEnzymeActivity.keeps`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert


/-- **The enzyme keeps at least the activity claimed**, at this time and every earlier one. -/
theorem VerifiedEnzymeActivity.keeps (V : VerifiedEnzymeActivity) {t' : ℝ} (h : t' ≤ (V.t : ℝ)) :
    (V.Amin : ℝ) ≤ EnzymeStability.activity V.A0 V.k t' := by
  have h_V_ok := V.ok
  simp only [EnzymeActivityCheck, Englib.ExpBounds.expLoQ_eq] at h_V_ok
  obtain ⟨hA, hk, hle⟩ := h_V_ok
  have e := ExpBounds.expLo_le (-(V.k * V.t))
  push_cast at e
  have hA' : (0 : ℝ) ≤ V.A0 := by exact_mod_cast hA
  have h2 : ((V.Amin : ℚ) : ℝ) ≤ ((V.A0 * ExpBounds.expLo (-(V.k * V.t)) : ℚ) : ℝ) := by
    exact_mod_cast hle
  push_cast at h2
  have h3 : (V.Amin : ℝ) ≤ EnzymeStability.activity V.A0 V.k V.t := by
    unfold EnzymeStability.activity
    exact h2.trans (mul_le_mul_of_nonneg_left e hA')
  exact h3.trans (EnzymeStability.activity_anti hA' (by exact_mod_cast hk) h)

end Englib.Cert
