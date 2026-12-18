/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Finance.Bond
public import Englib.Finance.Bond

/-!
# Bond price certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedBond.price_ge`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert


/-- **The bond is worth at least the price claimed**, at the yield and any lower one above −1. -/
theorem VerifiedBond.price_ge (V : VerifiedBond) {y' : ℚ} (hy : 0 < 1 + y') (h : y' ≤ V.y) :
    V.P ≤ Bond.price V.cp V.F y' V.n := by
  have h_V_ok := V.ok
  simp only [BondCheck, Englib.Bond.priceQ_eq] at h_V_ok
  exact h_V_ok.2.2.2.trans (Bond.price_anti h_V_ok.1 h_V_ok.2.1 hy h V.n)

end Englib.Cert
