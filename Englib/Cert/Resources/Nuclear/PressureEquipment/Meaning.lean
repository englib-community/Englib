/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Resources.Nuclear.PressureEquipment
public import Englib.Resources.Nuclear.PressureEquipment

/-!
# Nuclear pressure equipment certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedSteel.complies`.
* `Cert.VerifiedCircuit.compliesGiven`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

open Nuclear

/-- Compliance. -/
theorem VerifiedSteel.complies (V : VerifiedSteel) : V.regulation.rule.Complies V.steel :=
  FerriticSteel.complies V.ok

end Englib.Cert

namespace Englib.Cert

open Nuclear

/-- Compliance, except for what needs evidence. -/
theorem VerifiedCircuit.compliesGiven (V : VerifiedCircuit) (p : Prop) :
    V.regulation.rule.CompliesGiven [V.regulation.remainingRef] (V.circuit p) :=
  CircuitInService.compliesGiven (V.ok p)

end Englib.Cert
