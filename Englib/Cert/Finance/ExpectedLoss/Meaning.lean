/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Finance.ExpectedLoss
public import Englib.Finance.ExpectedLoss

/-!
# Expected credit loss certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedExpectedLoss.within`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The expected loss is at most the claim**, and so with any lower probability of default. -/
theorem VerifiedExpectedLoss.within (V : VerifiedExpectedLoss) {p : ℚ} (h : p ≤ V.pd) :
    ExpectedLoss.loss p V.lgd V.ead ≤ V.L :=
  (ExpectedLoss.loss_mono V.ok.1 h).trans V.ok.2

end Englib.Cert
