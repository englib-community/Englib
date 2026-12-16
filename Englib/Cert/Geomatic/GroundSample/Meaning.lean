/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Geomatic.GroundSample
public import Englib.Geomatic.Photogrammetry

/-!
# Ground sample distance certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedGroundSample.gsd_le`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The ground sample distance is at most the claim**, at this height and any lower one. -/
theorem VerifiedGroundSample.gsd_le (V : VerifiedGroundSample) {H' : ℚ} (h : H' ≤ V.H) :
    Photogrammetry.gsd H' V.p V.f ≤ V.g := by
  obtain ⟨hp, hf, hg⟩ := V.ok
  refine le_trans ?_ hg
  unfold Photogrammetry.gsd
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h hp) hf.le

end Englib.Cert
