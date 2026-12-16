/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.OtherEngineering.ChuteSlide
public import Englib.OtherEngineering.Chute

/-!
# Chute sliding certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedChuteSlide.slides`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The material slides**, at least as fast as claimed: the friction is below the slope. -/
theorem VerifiedChuteSlide.slides (V : VerifiedChuteSlide) :
    V.a ≤ Chute.accel V.g V.s V.c V.mu ∧ V.mu * V.c < V.s := by
  obtain ⟨hg, ha, hle⟩ := V.ok
  exact ⟨hle, (Chute.slides_iff hg).1 (ha.trans_le hle)⟩

end Englib.Cert
