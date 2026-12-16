/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Biomedical.HeartRateRange
public import Englib.Biomedical.HeartRate

/-!
# Heart rate range certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedHeartRateRange.within`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **Every beat has a rate inside the range**, and so does any interval `y` between two recorded
ones. -/
theorem VerifiedHeartRateRange.within (V : VerifiedHeartRateRange) {i j : Fin V.n} {y : ℚ}
    (hi : V.rr i ≤ y) (hj : y ≤ V.rr j) :
    V.lo ≤ HeartRate.rate y ∧ HeartRate.rate y ≤ V.hi :=
  ⟨(V.ok j).2.1.trans (HeartRate.rate_anti ((V.ok i).1.trans_le hi) hj),
    (HeartRate.rate_anti (V.ok i).1 hi).trans (V.ok i).2.2⟩

end Englib.Cert
