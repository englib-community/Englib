/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Environmental.CancerRisk
public import Englib.Environmental.CancerRisk

/-!
# Excess cancer risk certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedCancerRisk.within`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The risk is at most the claim**, and so at any lower concentration. -/
theorem VerifiedCancerRisk.within (V : VerifiedCancerRisk) {c : ℚ} (h : c ≤ V.C) :
    CancerRisk.risk V.SF c V.IR V.EF V.ED V.BW V.AT ≤ V.R := by
  obtain ⟨hSF, hx, hd, hR⟩ := V.ok
  exact (CancerRisk.risk_mono hSF hx hd h).trans hR

end Englib.Cert
