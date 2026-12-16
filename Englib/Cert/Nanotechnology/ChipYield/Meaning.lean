/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Nanotechnology.ChipYield
public import Englib.Core.Elementary.Exp
public import Englib.Nanotechnology.ChipYield

/-!
# Chip yield certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedChipYield.yield_ge`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert


/-- **The yield is at least the claim**, for this die and any smaller one. -/
theorem VerifiedChipYield.yield_ge (V : VerifiedChipYield) {B : ℝ} (hB : B ≤ V.A) :
    (V.Y : ℝ) ≤ ChipYield.yield V.D B := by
  have h_V_ok := V.ok
  simp only [ChipYieldCheck, Englib.ExpBounds.expLoQ_eq] at h_V_ok
  obtain ⟨hD, -, h⟩ := h_V_ok
  have e := ExpBounds.expLo_le (-(V.D * V.A))
  have h' : (V.Y : ℝ) ≤ ExpBounds.expLo (-(V.D * V.A)) := by exact_mod_cast h
  refine h'.trans (e.trans ?_)
  have := ChipYield.yield_anti (D := (V.D : ℝ)) (by exact_mod_cast hD) hB
  unfold ChipYield.yield at this ⊢
  push_cast
  exact this

end Englib.Cert
