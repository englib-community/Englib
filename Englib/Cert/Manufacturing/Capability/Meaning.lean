/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Manufacturing.Capability
public import Englib.Manufacturing.Capability
public import Std.Data.HashMap

/-!
# Machine certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedMachines.within`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **Every value a part needs is within its machine's limits.** -/
theorem VerifiedMachines.within (V : VerifiedMachines) {x : Capability.Need} (hx : x ∈ V.needs) :
    (∀ l ∈ x.lo, l ≤ x.value) ∧ ∀ u ∈ x.hi, x.value ≤ u :=
  Capability.within V.ok hx

end Englib.Cert
