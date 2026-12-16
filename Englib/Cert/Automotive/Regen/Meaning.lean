/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Automotive.Regen
public import Englib.Automotive.Regen

/-!
# Regenerative braking certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedRegenEnergy.returns`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The battery gets at least the energy claimed**, never more than the energy released. -/
theorem VerifiedRegenEnergy.returns (V : VerifiedRegenEnergy) :
    V.E ≤ Regen.recovered V.eta V.m V.v1 V.v2 ∧
      Regen.recovered V.eta V.m V.v1 V.v2 ≤ V.m * (V.v1 ^ 2 - V.v2 ^ 2) / 2 :=
  ⟨V.ok.2.2, Regen.recovered_le V.ok.1 V.ok.2.1⟩

end Englib.Cert
