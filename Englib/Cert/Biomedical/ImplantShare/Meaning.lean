/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Biomedical.ImplantShare
public import Englib.Biomedical.StressShielding

/-!
# Stress shielding certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedImplantShare.bone_ge`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert


/-- **The bone carries at least the share claimed**, `Eb Ab / (Ei Ai + Eb Ab)`. -/
theorem VerifiedImplantShare.bone_ge (V : VerifiedImplantShare) :
    V.b ≤ V.Eb * V.Ab / (V.Ei * V.Ai + V.Eb * V.Ab) := by
  have h_V_ok := V.ok
  simp only [ImplantShareCheck, Englib.StressShielding.implantShareQ_eq] at h_V_ok
  obtain ⟨hi, hb, h⟩ := h_V_ok
  rwa [StressShielding.boneShare (by linarith)] at h

end Englib.Cert
