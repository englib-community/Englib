/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Manufacturing.Effectiveness
public import Englib.Manufacturing.OEE

/-!
# Overall equipment effectiveness certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedEffectiveness.oee_ge`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The OEE is at least the claim**, and the claim is below each factor. -/
theorem VerifiedEffectiveness.oee_ge (V : VerifiedEffectiveness) :
    V.m ≤ OEE.oee V.a V.p V.q ∧ V.m ≤ V.a ∧ V.m ≤ V.p ∧ V.m ≤ V.q := by
  obtain ⟨a0, a1, p0, p1, q0, q1, hm⟩ := V.ok
  obtain ⟨ha, hp, hq⟩ := OEE.oee_le a0 a1 p0 p1 q0 q1
  exact ⟨hm, hm.trans ha, hm.trans hp, hm.trans hq⟩

end Englib.Cert
