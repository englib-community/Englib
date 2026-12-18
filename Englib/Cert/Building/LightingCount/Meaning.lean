/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Building.LightingCount
public import Englib.Building.Lighting

/-!
# Lighting count certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedLightingCount.lit`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert


/-- **The luminaires give at least the illuminance claimed**, and so do more; the lumen method's
count is at most `N`. -/
theorem VerifiedLightingCount.lit (V : VerifiedLightingCount) {m : ℕ} (h : V.N ≤ m) :
    V.E ≤ Lighting.illuminance m V.phi V.U V.M V.A ∧
      Lighting.count V.E V.A V.phi V.U V.M ≤ V.N := by
  obtain ⟨hA, hF, hE⟩ := V.ok
  refine ⟨hE.trans ?_, Lighting.count_least hA hF hE⟩
  unfold Lighting.illuminance
  have hm : (V.N : ℚ) ≤ m := by exact_mod_cast h
  have : (V.N : ℚ) * V.phi * V.U * V.M = V.N * (V.phi * V.U * V.M) := by ring
  have : (m : ℚ) * V.phi * V.U * V.M = m * (V.phi * V.U * V.M) := by ring
  exact div_le_div_of_nonneg_right (by nlinarith) hA.le

end Englib.Cert
