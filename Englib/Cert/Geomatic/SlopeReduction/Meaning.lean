/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Geomatic.SlopeReduction
public import Englib.Core.Elementary.Sqrt
public import Englib.Geomatic.SlopeDistance

/-!
# Slope distance reduction certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedSlopeReduction.horizontal_mem`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert


/-- **The horizontal distance is in the range.** -/
theorem VerifiedSlopeReduction.horizontal_mem (V : VerifiedSlopeReduction) :
    (V.lo : ℝ) ≤ SlopeDistance.horizontal V.s V.h ∧ SlopeDistance.horizontal V.s V.h ≤ V.hi := by
  obtain ⟨h0, h1, hl, hh⟩ := V.ok
  have h0' : (0 : ℝ) ≤ V.lo := by exact_mod_cast h0
  have h1' : (0 : ℝ) ≤ V.hi := by exact_mod_cast h1
  have hl' : (V.lo : ℝ) ^ 2 ≤ (V.s : ℝ) ^ 2 - (V.h : ℝ) ^ 2 := by exact_mod_cast hl
  have hh' : (V.s : ℝ) ^ 2 - (V.h : ℝ) ^ 2 ≤ (V.hi : ℝ) ^ 2 := by exact_mod_cast hh
  unfold SlopeDistance.horizontal
  exact ⟨Real.le_sqrt_of_sq_le hl', Real.sqrt_le_iff.2 ⟨h1', hh'⟩⟩

end Englib.Cert
