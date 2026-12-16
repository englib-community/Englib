/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Geomatic.Trilateration
public import Englib.Geomatic.Position

/-!
# Trilateration certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedTrilateration.unique`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The point is the only one at these distances.** -/
theorem VerifiedTrilateration.unique (V : VerifiedTrilateration) {x' y' : ℚ}
    (hA : Position.distSq x' y' V.ax V.ay = V.dA) (hB : Position.distSq x' y' V.bx V.by_ = V.dB)
    (hC : Position.distSq x' y' V.cx V.cy = V.dC) : x' = V.x ∧ y' = V.y := by
  obtain ⟨hl, h1, h2, h3⟩ := V.ok
  exact Position.unique (hA.trans h1.symm) (hB.trans h2.symm) (hC.trans h3.symm) hl

end Englib.Cert
