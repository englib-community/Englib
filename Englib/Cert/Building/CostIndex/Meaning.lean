/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Building.CostIndex
public import Englib.Building.CostIndex

/-!
# Cost index update certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedCostIndex.within`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The updated cost is within the budget**, also when updated through any intermediate index. -/
theorem VerifiedCostIndex.within (V : VerifiedCostIndex) {Im : ℚ} (hm : Im ≠ 0) :
    CostIndex.update (CostIndex.update V.C V.I0 Im) Im V.I1 ≤ V.B := by
  rw [CostIndex.update_trans V.C V.ok.1.ne' hm]
  exact V.ok.2

end Englib.Cert
