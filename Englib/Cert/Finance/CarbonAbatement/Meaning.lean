/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Finance.CarbonAbatement
public import Englib.Finance.CarbonPrice

/-!
# Carbon abatement certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedCarbonAbatement.pays`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The project pays**: its net value is not negative at this price and any higher one. -/
theorem VerifiedCarbonAbatement.pays (V : VerifiedCarbonAbatement) {q : ℚ} (h : V.p ≤ q) :
    0 ≤ CarbonPrice.net q V.t V.C :=
  (CarbonPrice.net_nonneg_iff V.ok.1).2 (V.ok.2.trans h)

end Englib.Cert
