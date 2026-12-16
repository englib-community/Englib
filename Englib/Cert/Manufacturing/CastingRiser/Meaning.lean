/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Manufacturing.CastingRiser
public import Englib.Manufacturing.Casting

/-!
# Casting riser certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedCastingRiser.later`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert


/-- **The riser freezes after the casting**, for any mould constant `B ≥ 0`. -/
theorem VerifiedCastingRiser.later (V : VerifiedCastingRiser) {B : ℚ} (hB : 0 ≤ B) :
    Casting.time B (Casting.modulus V.Vc V.Ac) ≤ Casting.time B (Casting.modulus V.Vr V.Ar) := by
  have h_V_ok := V.ok
  simp only [CastingRiserCheck, Englib.Casting.modulusQ_eq] at h_V_ok
  obtain ⟨hA, -, hV, hf, h⟩ := h_V_ok
  have hM : 0 ≤ Casting.modulus V.Vc V.Ac := div_nonneg hV hA.le
  refine Casting.time_mono hB hM (le_trans ?_ h)
  nlinarith

end Englib.Cert
