/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Materials.HallPetch
public import Englib.Core.Elementary.Sqrt
public import Englib.Materials.GrainSize

/-!
# Hall–Petch yield strength certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedHallPetch.yield_ge`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert


/-- **The metal yields at least at the stress claimed**, and so does any finer grain. -/
theorem VerifiedHallPetch.yield_ge (V : VerifiedHallPetch) {d' : ℝ} (hd' : 0 < d')
    (h : d' ≤ V.d) : (V.smin : ℝ) ≤ GrainSize.yieldStress V.s0 V.k d' := by
  obtain ⟨hk, hd, b, hle⟩ := V.ok
  have u := SqrtBounds.le_hi b
  have hk' : (0 : ℝ) ≤ V.k := by exact_mod_cast hk
  have hs : 0 < √(V.d : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hd)
  have key : (V.k : ℝ) / (SqrtBounds.hi V.d : ℝ) ≤ V.k / √(V.d : ℝ) :=
    div_le_div_of_nonneg_left hk' hs u
  have h2 : ((V.smin : ℚ) : ℝ) ≤ ((V.s0 + V.k / SqrtBounds.hi V.d : ℚ) : ℝ) := by
    exact_mod_cast hle
  push_cast at h2
  have h3 : (V.smin : ℝ) ≤ GrainSize.yieldStress V.s0 V.k V.d := by
    unfold GrainSize.yieldStress
    linarith
  exact h3.trans (GrainSize.yieldStress_anti hk' hd' h)

end Englib.Cert
