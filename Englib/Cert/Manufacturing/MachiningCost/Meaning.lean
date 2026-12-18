/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Manufacturing.MachiningCost
public import Englib.Manufacturing.Machining

/-!
# Machining cost certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedMachiningCost.cost_le`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The cost is at most the claim**, and so is the cost at the best speed `w`
(where `k b wᵏ⁺¹ = a`). -/
theorem VerifiedMachiningCost.cost_le (V : VerifiedMachiningCost) {w : ℚ} (hw : 0 < w)
    (h : V.k * V.b * w ^ (V.k + 1) = V.a) :
    Machining.cost V.a V.b V.k V.v ≤ V.C ∧ Machining.cost V.a V.b V.k w ≤ V.C := by
  obtain ⟨hv, hb, hC⟩ := V.ok
  exact ⟨hC, (Machining.cost_le hb hv hw h).trans hC⟩

end Englib.Cert
