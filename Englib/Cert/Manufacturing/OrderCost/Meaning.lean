/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Manufacturing.OrderCost
public import Englib.Manufacturing.Inventory
public import Englib.Core.Elementary.Sqrt

/-!
# Order quantity cost certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedOrderCost.cost_le`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert


/-- **The yearly cost is at most the claim**, and the claim is at least the cost at the economic
order quantity `q` (any `q` with `H q² = 2 D S`). -/
theorem VerifiedOrderCost.cost_le (V : VerifiedOrderCost) (hH : 0 < V.H) {q : ℚ}
    (he : V.H * q ^ 2 = 2 * V.D * V.S) :
    Inventory.cost V.D V.S V.H V.Q ≤ V.C ∧ Inventory.cost V.D V.S V.H q ≤ V.C :=
  ⟨V.ok.2, (Inventory.cost_ge hH V.ok.1 he).trans V.ok.2⟩

end Englib.Cert
