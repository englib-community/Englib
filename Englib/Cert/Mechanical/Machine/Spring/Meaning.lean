/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Mechanical.Machine.Spring
public import Englib.Mechanical.Machine.Spring

/-!
# Spring certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedSpring.stress_room`.
-/

@[expose] public section

open Englib.Cert

namespace Englib.Cert

/-- **The stress is allowed and the coils do not touch.** -/
theorem VerifiedSpring.stress_room (V : VerifiedSpring) {F : ℝ} (h0 : 0 ≤ F)
    (hF : F ≤ V.data.force) :
    Spring.shear F V.data.coil V.data.wire V.data.correction ≤ V.data.allowed ∧
      8 * F * (V.data.coil : ℝ) ^ 3 * V.data.turns /
        (V.data.modulus * (V.data.wire : ℝ) ^ 4) ≤ V.data.room := Spring.Design.ok V.ok h0 hF

end Englib.Cert
