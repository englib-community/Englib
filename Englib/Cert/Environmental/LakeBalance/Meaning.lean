/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Environmental.LakeBalance
public import Englib.Environmental.LakeBalance

/-!
# Lake pollutant balance certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedLakeBalance.within`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The lake settles at most at the concentration claimed**, and so with faster decay. -/
theorem VerifiedLakeBalance.within (V : VerifiedLakeBalance) {k' : ℚ} (h : V.k ≤ k') :
    LakeBalance.concentration V.W V.Q k' V.Vl ≤ V.C := by
  obtain ⟨hW, hV, hp, hC⟩ := V.ok
  exact (LakeBalance.concentration_anti hW hV hp h).trans hC

end Englib.Cert
