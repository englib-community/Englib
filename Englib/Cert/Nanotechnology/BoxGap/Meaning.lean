/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Nanotechnology.BoxGap
public import Englib.Nanotechnology.Box

/-!
# Quantum confinement gap certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedBoxGap.gap_ge`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert


/-- **The gap is at least the claim**, `(2n + 1) c / L²`, and every smaller box has a larger one. -/
theorem VerifiedBoxGap.gap_ge (V : VerifiedBoxGap) {L' : ℚ} (h0 : 0 < L') (h : L' ≤ V.L) :
    V.g ≤ (2 * V.n + 1) * V.c / L' ^ 2 := by
  have h_V_ok := V.ok
  simp only [BoxGapCheck, Englib.Box.levelQ_eq] at h_V_ok
  obtain ⟨hc, hL, hg⟩ := h_V_ok
  rw [Box.gap] at hg
  refine hg.trans ?_
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ h0.le h 2)

end Englib.Cert
