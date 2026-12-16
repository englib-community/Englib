/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Aerospace.Transfer
public import Englib.Core.Elementary.Sqrt
public import Englib.Aerospace.Transfer

/-!
# Orbit transfer certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedTransfer.deltaV_le`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert


/-- **The transfer needs at most the push claimed**: `Δv ≤ budget`. -/
theorem VerifiedTransfer.deltaV_le (V : VerifiedTransfer) :
    Transfer.deltaV V.μ V.r V.R ≤ V.budget := by
  obtain ⟨-, -, -, ba, bl, bc, bd, hb⟩ := V.ok
  have ea := SqrtBounds.lo_le ba
  have el := SqrtBounds.le_hi bl
  have ec := SqrtBounds.le_hi bc
  have ed := SqrtBounds.lo_le bd
  have hb' : ((transferHi V.μ V.r V.R : ℚ) : ℝ) ≤ V.budget := by exact_mod_cast hb
  simp only [transferHi, transferSquares] at hb' ea el ec ed
  simp only [Transfer.deltaV, Transfer.lowSpeed, Transfer.circular, Transfer.highSpeed]
  push_cast at hb' ea el ec ed ⊢
  linarith

end Englib.Cert
