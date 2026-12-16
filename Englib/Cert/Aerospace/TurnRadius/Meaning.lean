/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Aerospace.TurnRadius
public import Englib.Core.Elementary.Sqrt
public import Englib.Aerospace.TurnRadius

/-!
# Level turn radius certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedTurnRadius.within`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert


/-- **The aircraft turns within the radius claimed**, at this load factor and any higher one. -/
theorem VerifiedTurnRadius.within (V : VerifiedTurnRadius) {n' : ℝ} (h : (V.n : ℝ) ≤ n') :
    TurnRadius.radius V.v V.g n' ≤ V.Rm := by
  obtain ⟨hg, hn, b, hl, hle⟩ := V.ok
  have l := SqrtBounds.lo_le b
  push_cast at l
  have hg' : (0 : ℝ) < V.g := by exact_mod_cast hg
  have hn' : (1 : ℝ) < V.n := by exact_mod_cast hn
  have hl' : (0 : ℝ) < (SqrtBounds.lo (V.n ^ 2 - 1) : ℝ) := by exact_mod_cast hl
  have h2 : (((V.v ^ 2 / (V.g * SqrtBounds.lo (V.n ^ 2 - 1))) : ℚ) : ℝ) ≤ (V.Rm : ℝ) := by
    exact_mod_cast hle
  push_cast at h2
  have key : TurnRadius.radius V.v V.g V.n ≤
      (V.v : ℝ) ^ 2 / (V.g * (SqrtBounds.lo (V.n ^ 2 - 1) : ℝ)) := by
    unfold TurnRadius.radius
    exact div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos hg' hl')
      (mul_le_mul_of_nonneg_left l hg'.le)
  exact (TurnRadius.radius_anti hg' hn' h).trans (key.trans h2)

end Englib.Cert
