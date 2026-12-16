/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Manufacturing.LithographyResolution
public import Englib.Manufacturing.Lithography

/-!
# Lithography resolution certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedLithographyResolution.prints`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The feature prints with the depth of focus claimed**, and any shorter wavelength resolves
it. -/
theorem VerifiedLithographyResolution.prints (V : VerifiedLithographyResolution) {w' : ℚ}
    (h : w' ≤ V.w) :
    Lithography.resolution V.k1 w' V.NA ≤ V.F ∧ V.D ≤ Lithography.depthOfFocus V.k2 V.w V.NA := by
  obtain ⟨hk, hNA, hF, hD⟩ := V.ok
  exact ⟨(Lithography.resolution_mono hk hNA h).trans hF, hD⟩

end Englib.Cert
