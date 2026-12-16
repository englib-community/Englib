/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Materials.ThermalShock
public import Englib.Materials.ThermalShock

/-!
# Thermal shock certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedThermalShock.within`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The jump is at most the largest jump allowed.** -/
theorem VerifiedThermalShock.within (V : VerifiedThermalShock) :
    V.ΔT ≤ ThermalShock.maxJump V.σf V.ν V.E V.α :=
  (ThermalShock.survives_iff V.ok.1 V.ok.2.1).1 V.ok.2.2

end Englib.Cert
