/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Nanotechnology.SpecificSurface
public import Englib.Nanotechnology.SurfaceArea

/-!
# Specific surface area certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedSpecificSurface.surface_ge`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert


/-- **The particles have at least the specific surface claimed**, and so do any smaller ones. -/
theorem VerifiedSpecificSurface.surface_ge (V : VerifiedSpecificSurface) {s : ℝ} (hs : 0 < s)
    (h : s ≤ V.r) : (V.S : ℝ) ≤ SurfaceArea.specific V.rho s := by
  obtain ⟨hρ, hr, hS⟩ := V.ok
  have hρ' : (0 : ℝ) < V.rho := by exact_mod_cast hρ
  have hS' : (V.S : ℝ) * (V.rho * V.r) ≤ 3 := by exact_mod_cast hS
  unfold SurfaceArea.specific
  rw [le_div_iff₀ (by positivity)]
  rcases le_or_gt (V.S : ℝ) 0 with h0 | h0
  · have : 0 ≤ (V.rho : ℝ) * s := by positivity
    nlinarith
  · have : (V.rho : ℝ) * s ≤ V.rho * V.r := mul_le_mul_of_nonneg_left h hρ'.le
    nlinarith

end Englib.Cert
