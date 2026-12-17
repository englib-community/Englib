/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.EnvironmentalBiotech.Bioremediation
public import Englib.Core.Elementary.Log
public import Englib.EnvironmentalBiotech.Bioremediation

/-!
# Remediation certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedRemediation.reached`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert


/-- **At the time `t`, and at any later time, the level is at most the target.** -/
theorem VerifiedRemediation.reached (V : VerifiedRemediation) {s : ℝ} (hs : (V.t : ℝ) ≤ s) :
    Bioremediation.conc V.C₀ V.k s ≤ V.Ct := by
  have h_V_ok := V.ok
  simp only [RemediationOk, Englib.LogBounds.OkQ_eq, Englib.LogBounds.chooseQ_eq,
      Englib.LogBounds.hiQ_eq] at h_V_ok
  obtain ⟨h0, ht, hk, hok, hhi⟩ := h_V_ok
  have hlog := (LogBounds.mem hok remediationTerms).2
  have hhi' : ((LogBounds.hi (V.C₀ / V.Ct) (LogBounds.choose (V.C₀ / V.Ct)) remediationTerms : ℚ)
      : ℝ) ≤ (V.k : ℝ) * V.t := by exact_mod_cast hhi
  have h0' : (0 : ℝ) < V.C₀ := by exact_mod_cast h0
  have ht' : (0 : ℝ) < V.Ct := by exact_mod_cast ht
  have hq : (0 : ℝ) < ((V.C₀ / V.Ct : ℚ) : ℝ) := by exact_mod_cast div_pos h0 ht
  have h1 := (Real.log_le_iff_le_exp hq).1 (hlog.trans hhi')
  push_cast at h1
  rw [div_le_iff₀ ht'] at h1
  refine le_trans (Bioremediation.conc_anti h0'.le (by exact_mod_cast hk) hs) ?_
  unfold Bioremediation.conc
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  linarith

end Englib.Cert
