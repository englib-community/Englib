/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.IndustrialBiotech.Aeration
public import Englib.IndustrialBiotech.Aeration

/-!
# Aeration certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedAeration.enough`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert


/-- **The steady oxygen level is at least the minimum**, also for any lower demand. -/
theorem VerifiedAeration.enough (V : VerifiedAeration) {our : ℚ} (h : our ≤ V.our) :
    V.cmin ≤ Aeration.steady V.kLa V.Cs our := by
  have h_V_ok := V.ok
  simp only [Englib.Aeration.steadyQ_eq] at h_V_ok
  refine h_V_ok.2.trans ?_
  unfold Aeration.steady
  have := div_le_div_of_nonneg_right h h_V_ok.1.le
  linarith

end Englib.Cert
