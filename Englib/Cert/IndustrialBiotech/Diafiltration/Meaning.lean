/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.IndustrialBiotech.Diafiltration
public import Englib.Core.Elementary.Exp
public import Englib.IndustrialBiotech.Diafiltration

/-!
# Diafiltration certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedDiafiltration.washed`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert


/-- **At most the concentration claimed is left**, and so after more diavolumes. -/
theorem VerifiedDiafiltration.washed (V : VerifiedDiafiltration) {N' : ℝ} (h : (V.N : ℝ) ≤ N') :
    Diafiltration.left V.C0 N' V.s ≤ V.C := by
  have h_V_ok := V.ok
  simp only [DiafiltrationCheck, Englib.ExpBounds.expHiQ_eq] at h_V_ok
  obtain ⟨hC0, hs, hle⟩ := h_V_ok
  have e := ExpBounds.le_expHi (-(V.N * V.s))
  push_cast at e
  have hC0' : (0 : ℝ) ≤ V.C0 := by exact_mod_cast hC0
  have h2 : ((V.C0 * ExpBounds.expHi (-(V.N * V.s)) : ℚ) : ℝ) ≤ (V.C : ℝ) := by
    exact_mod_cast hle
  push_cast at h2
  have h3 : Diafiltration.left V.C0 V.N V.s ≤ V.C := by
    unfold Diafiltration.left
    exact (mul_le_mul_of_nonneg_left e hC0').trans h2
  exact (Diafiltration.left_anti hC0' (by exact_mod_cast hs) h).trans h3

end Englib.Cert
