/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Mechanical.Machine.Bearing
public import Englib.Mechanical.Machine.Bearing

/-!
# Bearing certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedBearing.within`.
-/

@[expose] public section

open Englib.Cert

namespace Englib.Cert

/-- **The share of the life used is at most the limit**, also for any smaller loads. -/
theorem VerifiedBearing.within (V : VerifiedBearing) {P : Fin V.n → ℚ} (h0 : ∀ i, 0 < P i)
    (h : ∀ i, P i ≤ V.P i) : Bearing.damage V.C V.p V.N P ≤ V.D := by
  obtain ⟨hC, hNP, hD⟩ := V.ok
  rw [Bearing.damageQ_eq] at hD
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) hD
  have hl : 0 < Bearing.life V.C V.p (V.P i) := pow_pos (div_pos hC (hNP i).2) _
  exact div_le_div_of_nonneg_left (hNP i).1 hl (Bearing.life_anti V.p hC.le (h0 i) (h i))

end Englib.Cert
