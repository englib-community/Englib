/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Biomedical.Muscle
public import Englib.Biomedical.Biomechanics

/-!
# Muscle force certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedMuscle.forces_le`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert


/-- **Every balance has a muscle force at most the claim**, and a joint force at most the claim
less the weight. -/
theorem VerifiedMuscle.forces_le (V : VerifiedMuscle) {M J : ℚ}
    (h : Biomechanics.IsHeld V.W V.a V.b M J) : M ≤ V.Mmax ∧ J ≤ V.Mmax - V.W := by
  have hM := h.muscle V.ok.1.ne'
  have hM' : M ≤ V.Mmax := hM ▸ V.ok.2
  exact ⟨hM', by linarith [h.force]⟩

end Englib.Cert
