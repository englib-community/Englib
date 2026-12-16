/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Materials.Fracture
public import Englib.Materials.Fracture

/-!
# Crack certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedCrack.intensity_le`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The stress intensity is at most the toughness**, also for any smaller stress or crack. -/
theorem VerifiedCrack.intensity_le (V : VerifiedCrack) {s a : ℝ} (hs0 : 0 ≤ s)
    (hs : s ≤ V.c.stress) (ha0 : 0 ≤ a) (ha : a ≤ V.c.size) :
    V.c.shape * s * √(Real.pi * a) ≤ V.c.toughness :=
  Fracture.Crack.intensity_le V.ok hs0 hs ha0 ha

end Englib.Cert
