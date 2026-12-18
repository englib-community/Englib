/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.Verification
public import Englib.Core.Verification.GridConvergence

/-!
# Code and solution verification certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedOrderOfAccuracy.mem`.
* `Cert.VerifiedGridConvergence.gci_le`.
-/

@[expose] public section

open Englib.Run Englib.Cert Englib.Verification

namespace Englib.Cert

/-- **The observed order on the two finest meshes is within the tolerance of the formal order**:
`p_f − tol ≤ ln (e_c / e_f) / ln (h_c / h_f) ≤ p_f + tol`, over the reals. -/
theorem VerifiedOrderOfAccuracy.mem (V : VerifiedOrderOfAccuracy) :
    ((V.pf - V.tol : ℚ) : ℝ) ≤ observedOrder ((V.hc / V.hf : ℚ) : ℝ) V.ec V.ef ∧
      observedOrder ((V.hc / V.hf : ℚ) : ℝ) V.ec V.ef ≤ ((V.pf + V.tol : ℚ) : ℝ) := by
  obtain ⟨hf, hfc, hef, hec, -, hlo, hhi⟩ := V.ok
  have hr : (1 : ℝ) < ((V.hc / V.hf : ℚ) : ℝ) := by
    have : (1 : ℚ) < V.hc / V.hf := (one_lt_div hf).2 hfc
    exact_mod_cast this
  have hc' : (0 : ℝ) < V.ec := by exact_mod_cast hec
  have hf' : (0 : ℝ) < V.ef := by exact_mod_cast hef
  constructor
  · have key := le_observedOrder_iff hr hc' hf' (V.pf - V.tol).num (V.pf - V.tol).den_pos
    have e : (((V.pf - V.tol : ℚ)) : ℝ) = ((V.pf - V.tol).num : ℝ) / (V.pf - V.tol).den := by
      rw [← Rat.cast_intCast, ← Rat.cast_natCast, ← Rat.cast_div, Rat.num_div_den]
    rw [e, key]
    exact_mod_cast hlo
  · have key := observedOrder_le_iff hr hc' hf' (V.pf + V.tol).num (V.pf + V.tol).den_pos
    have e : (((V.pf + V.tol : ℚ)) : ℝ) = ((V.pf + V.tol).num : ℝ) / (V.pf + V.tol).den := by
      rw [← Rat.cast_intCast, ← Rat.cast_natCast, ← Rat.cast_div, Rat.num_div_den]
    rw [e, key]
    exact_mod_cast hhi

/-- **The claimed uncertainty is at least the grid convergence index** of Table 8.1
(Eq. (8.78)), with the real logarithm, power and square root. -/
theorem VerifiedGridConvergence.gci_le (V : VerifiedGridConvergence) :
    match V with
    | .three r pf f₁ f₂ f₃ U _ =>
        GridConvergence.gci (GridConvergence.table81 r pf f₁ f₂ f₃).1 r
          (GridConvergence.table81 r pf f₁ f₂ f₃).2 f₁ f₂ ≤ U
    | .two r pf f₁ f₂ U _ => GridConvergence.gci (GridConvergence.fsOther : ℝ) r pf f₁ f₂ ≤ U := by
  cases V with
  | three r pf f₁ f₂ f₃ U ok => exact (GridConvergence.CheckQ_eq r pf f₁ f₂ f₃ U ▸ ok).gci_le
  | two r pf f₁ f₂ U ok => exact (GridConvergence.TwoCheckQ_eq r pf f₁ f₂ U ▸ ok).gci_le

end Englib.Cert
