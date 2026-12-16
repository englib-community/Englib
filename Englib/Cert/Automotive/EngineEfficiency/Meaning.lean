/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Automotive.EngineEfficiency
public import Englib.Automotive.FuelUse

/-!
# Engine efficiency certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedEngineEfficiency.efficiency_ge`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The efficiency is at least the claim**, for this consumption and any lower one. -/
theorem VerifiedEngineEfficiency.efficiency_ge (V : VerifiedEngineEfficiency) {b' : ℚ}
    (hb : 0 < b') (h : b' ≤ V.b) : V.eta ≤ FuelUse.efficiency b' V.H :=
  V.ok.2.2.trans (FuelUse.efficiency_anti hb V.ok.2.1 h)

end Englib.Cert
