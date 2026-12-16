/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Chemical.CombustionAir
public import Englib.Chemical.Combustion

/-!
# Combustion air certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedCombustionAir.ratio_ge`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The air ratio is at least the claim and oxygen is left over** in the flue gas, whatever the
nitrogen in the air. -/
theorem VerifiedCombustionAir.ratio_ge (V : VerifiedCombustionAir) (r : ℚ) :
    V.n ≤ V.s / Combustion.oxygen V.x V.y V.z ∧
      0 ≤ (Combustion.flue V.x V.y V.z (V.s / Combustion.oxygen V.x V.y V.z) r).o2 := by
  obtain ⟨ho, hn, hs⟩ := V.ok
  have h1 : V.n ≤ V.s / Combustion.oxygen V.x V.y V.z := (le_div_iff₀ ho).2 hs
  exact ⟨h1, (Combustion.o2_nonneg_iff ho).2 (hn.trans h1)⟩

end Englib.Cert
