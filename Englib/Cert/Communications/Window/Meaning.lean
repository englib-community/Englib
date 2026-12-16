/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Communications.Window
public import Englib.Communications.Window

/-!
# Sliding window certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedWindow.full`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert


/-- **The link is always busy** when the claim is 1. -/
theorem VerifiedWindow.full (V : VerifiedWindow) (h : V.u = 1) :
    1 + 2 * (V.tp / V.tf) ≤ V.W := by
  have h_V_ok := V.ok
  simp only [Englib.Window.utilizationQ_eq] at h_V_ok
  have h0 : 0 ≤ V.tp / V.tf := div_nonneg V.hdata.1 V.hdata.2.le
  refine (Window.full_iff h0).1 (le_antisymm (min_le_left _ _) ?_)
  simpa [h] using h_V_ok

end Englib.Cert
