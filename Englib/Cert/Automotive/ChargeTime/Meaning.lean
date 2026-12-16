/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Automotive.ChargeTime
public import Englib.Automotive.ChargeTime

/-!
# Charging time certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedChargeTime.within`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The charge takes at most the time claimed**, and so with any more powerful charger. -/
theorem VerifiedChargeTime.within (V : VerifiedChargeTime) {P' : ℚ} (h : V.P ≤ P') :
    ChargeTime.time V.E P' V.eta ≤ V.T := by
  obtain ⟨hE, hP, hη, hT⟩ := V.ok
  exact (ChargeTime.time_anti hE hP hη h).trans hT

end Englib.Cert
