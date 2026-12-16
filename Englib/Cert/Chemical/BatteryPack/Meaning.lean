/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Chemical.BatteryPack
public import Englib.Chemical.BatteryPack

/-!
# Battery pack certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedBatteryPack.holds`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The pack holds the energy and runs the time claimed**; the energy is the number of cells times
the energy of one. -/
theorem VerifiedBatteryPack.holds (V : VerifiedBatteryPack) :
    V.E ≤ ((V.s * V.p : ℕ) : ℚ) * (V.v * V.cap) ∧ V.hrs ≤ BatteryPack.runtime V.p V.cap V.I :=
  ⟨BatteryPack.energy_eq V.s V.p V.v V.cap ▸ V.ok.2.1, V.ok.2.2⟩

end Englib.Cert
