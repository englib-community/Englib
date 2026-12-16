/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Nanotechnology.ConfinementEnergy
public import Englib.Core.Constants
public import Englib.Nanotechnology.SizeEffects

/-!
# Confinement energy certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedConfinementEnergy.within`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert


/-- **The level is at most the energy claimed**, in this box and any wider one. -/
theorem VerifiedConfinementEnergy.within (V : VerifiedConfinementEnergy) {L' : ℝ}
    (h : (V.L : ℝ) ≤ L') : Nano.boxEnergy Constants.planck V.m L' V.n ≤ V.E := by
  obtain ⟨hm, hL, hn, hE⟩ := V.ok
  have a : (((V.n : ℚ) ^ 2 * Constants.planck ^ 2 / (8 * V.m * V.L ^ 2) : ℚ) : ℝ) ≤ (V.E : ℝ) :=
    by exact_mod_cast hE
  push_cast at a
  have b : Nano.boxEnergy Constants.planck V.m V.L V.n ≤ V.E := by
    unfold Nano.boxEnergy; exact a
  rcases h.lt_or_eq with h | h
  · exact (Nano.boxEnergy_lt (by exact_mod_cast Constants.pos.2.1.ne') (by exact_mod_cast hm)
      (by exact_mod_cast hL) h hn).le.trans b
  · rw [← h]; exact b

end Englib.Cert
