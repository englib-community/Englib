/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Electronics.SwitchingPower
public import Englib.Electronics.Switching

/-!
# Switching power certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedSwitchingPower.power_le`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The chip uses at most the power claimed**, energy per cycle times clock. -/
theorem VerifiedSwitchingPower.power_le (V : VerifiedSwitchingPower) :
    Switching.energyPerCycle V.a V.C V.Vdd * V.f ≤ V.P :=
  Switching.power_eq V.a V.C V.Vdd V.f ▸ V.ok

end Englib.Cert
