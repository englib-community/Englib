/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Building.HotWater
public import Englib.Building.HotWater

/-!
# Hot water energy certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedHotWater.within`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The heating uses at most the energy claimed**, and so with any more efficient heater. -/
theorem VerifiedHotWater.within (V : VerifiedHotWater) {η : ℚ} (h : V.eta ≤ η) :
    HotWater.energy V.m V.c V.dT η ≤ V.E :=
  (HotWater.energy_anti V.ok.1 V.ok.2.1 h).trans V.ok.2.2

end Englib.Cert
