/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Maritime.BrakePower
public import Englib.Maritime.Propulsion

/-!
# Ship brake power certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedBrakePower.covers`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The installed power covers the brake power**, which is at least the effective power. -/
theorem VerifiedBrakePower.covers (V : VerifiedBrakePower) :
    Propulsion.effective V.R V.v ≤ Propulsion.brake V.R V.v V.eH V.eO V.eR V.eS ∧
      Propulsion.brake V.R V.v V.eH V.eO V.eR V.eS ≤ V.P :=
  ⟨Propulsion.effective_le_brake V.ok.2.2.1 V.ok.1 V.ok.2.1, V.ok.2.2.2⟩

end Englib.Cert
