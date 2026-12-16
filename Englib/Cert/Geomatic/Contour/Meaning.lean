/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Geomatic.Contour
public import Englib.Geomatic.Contour

/-!
# Contour certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedContour.between`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The height lies between the two surveyed heights.** -/
theorem VerifiedContour.between (V : VerifiedContour) :
    min V.z₁ V.z₂ ≤ V.z ∧ V.z ≤ max V.z₁ V.z₂ := by
  rw [← V.ok.2.2]
  exact Contour.between V.ok.1 V.ok.2.1

end Englib.Cert
