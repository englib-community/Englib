/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.IndustrialBiotech.Recovery
public import Englib.IndustrialBiotech.Recovery

/-!
# Downstream recovery certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedRecovery.overall_ge`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert


/-- **The overall yield is at least the claim**, and every single step keeps at least as much. -/
theorem VerifiedRecovery.overall_ge (V : VerifiedRecovery) :
    V.Y ≤ Recovery.overall V.y ∧ ∀ j, V.Y ≤ V.y j := by
  have h_V_ok := V.ok
  simp only [RecoveryCheck, Englib.Recovery.overallQ_eq] at h_V_ok
  exact ⟨h_V_ok.2, fun j => h_V_ok.2.trans
    (Recovery.overall_le (fun i => (h_V_ok.1 i).1) (fun i => (h_V_ok.1 i).2) j)⟩

end Englib.Cert
