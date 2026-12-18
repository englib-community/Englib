/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.Structure.Combinations
public import Englib.Core.Structure.Envelope

/-!
# Load combination certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedCombinations.holds`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **For every combination and every point, `|∑ γᵢ aⱼᵢ| ≤ Cⱼ`.** -/
theorem VerifiedCombinations.holds (V : VerifiedCombinations) {γ : Fin V.a → ℚ}
    (hγ : Envelope.InBox V.lo V.hi γ) (j : Fin V.p) : |∑ i, γ i * V.E j i| ≤ V.C j := by
  rw [abs_le]
  have h := V.ok j
  rw [Envelope.worstQ_eq, Envelope.bestQ_eq] at h
  exact ⟨h.2.trans (Envelope.best_le hγ), (Envelope.le_worst hγ).trans h.1⟩

end Englib.Cert
