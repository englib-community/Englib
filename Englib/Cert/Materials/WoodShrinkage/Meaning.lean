/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Materials.WoodShrinkage
public import Englib.Materials.WoodMoisture

/-!
# Wood shrinkage certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedWoodShrinkage.shrink_le`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The wood shrinks at most by the claim**, drying to this moisture content or to any higher one;
it never grows on drying. -/
theorem VerifiedWoodShrinkage.shrink_le (V : VerifiedWoodShrinkage) {m' : ℚ} (h : V.m2 ≤ m') :
    WoodMoisture.shrink V.D V.s V.f V.m m' ≤ V.Smax := by
  obtain ⟨hD, hs, hf, -, hS⟩ := V.ok
  refine le_trans ?_ hS
  unfold WoodMoisture.shrink
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (sub_le_sub_left (min_le_min_right V.f h) _) (mul_nonneg hD hs)) hf.le

end Englib.Cert
