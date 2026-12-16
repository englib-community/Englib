/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Resources.CutoffGrade
public import Englib.Resources.Mining.Cutoff

/-!
# Cut-off grade certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedCutoffGrade.pays`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The rock pays**: the profit is not negative at this price and any higher one. -/
theorem VerifiedCutoffGrade.pays (V : VerifiedCutoffGrade) {P' : ℚ} (h : V.P ≤ P') :
    0 ≤ Cutoff.profit V.C P' V.r V.g := by
  obtain ⟨hC, hP, hr, hg⟩ := V.ok
  exact (Cutoff.profit_nonneg_iff (mul_pos (hP.trans_le h) hr)).2
    ((Cutoff.cutoff_anti hC hr hP h).trans hg)

end Englib.Cert
