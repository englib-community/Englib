/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Building.Reverberation
public import Englib.Building.Reverberation

/-!
# Reverberation certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedReverb.within`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert


/-- **The reverberation time is at most the target**, also when any surface absorbs more. -/
theorem VerifiedReverb.within (V : VerifiedReverb) {α : Fin V.n → ℚ} (h : ∀ i, V.α i ≤ α i) :
    Reverberation.time Reverberation.sabine V.V (Reverberation.absorption α V.S) ≤ V.T := by
  have h_V_ok := V.ok
  simp only [ReverbOk, Englib.Reverberation.absorptionQ_eq, Englib.Reverberation.timeQ_eq] at h_V_ok
  obtain ⟨hV, hS, hA, hT⟩ := h_V_ok
  refine le_trans (Reverberation.time_anti ?_ hA
    (Reverberation.absorption_mono (fun i => (hS i).2.2) h)) hT
  exact mul_nonneg (by norm_num [Reverberation.sabine]) hV

end Englib.Cert
