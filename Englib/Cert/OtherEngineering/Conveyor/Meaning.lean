/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.OtherEngineering.Conveyor
public import Englib.OtherEngineering.Conveyor

/-!
# Conveyor certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedConveyor.fast_enough`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The belt runs at least at the speed `Q / (ρ A)`.** -/
theorem VerifiedConveyor.fast_enough (V : VerifiedConveyor) : V.Q / (V.ρ * V.A) ≤ V.v :=
  (Conveyor.enough_iff V.ok.1 V.ok.2.1).1 V.ok.2.2

end Englib.Cert
