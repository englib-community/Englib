/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Building.EarnedValue
public import Englib.Building.EarnedValue

/-!
# Earned value forecast certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedEarnedValue.forecast_le`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The forecast is within the cap**; it is above the budget exactly when the cost so far is above
the value earned. -/
theorem VerifiedEarnedValue.forecast_le (V : VerifiedEarnedValue) :
    EarnedValue.estimate V.B V.EV V.AC ≤ V.cap ∧
      (V.B < EarnedValue.estimate V.B V.EV V.AC ↔ V.EV < V.AC) :=
  ⟨V.ok.2.2, EarnedValue.lt_estimate V.ok.1 V.ok.2.1⟩

end Englib.Cert
