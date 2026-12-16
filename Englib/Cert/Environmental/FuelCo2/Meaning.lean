/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Environmental.FuelCo2
public import Englib.Environmental.Combustion

/-!
# Fuel CO₂ cap certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedFuelCo2.co2_le`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The emission is at most the cap**, for this mass of fuel and any smaller one. -/
theorem VerifiedFuelCo2.co2_le (V : VerifiedFuelCo2) {m' : ℚ} (h : m' ≤ V.m) :
    Combustion.co2 m' V.cs V.Mco2 V.Mc ≤ V.E := by
  obtain ⟨hc, hM, hMc, hE⟩ := V.ok
  exact (Combustion.le_cap_iff hc hM hMc).2 (h.trans ((Combustion.le_cap_iff hc hM hMc).1 hE))

end Englib.Cert
