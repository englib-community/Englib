/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Communications.FarField
public import Englib.Communications.Antenna

/-!
# Far-field distance certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedFarField.far`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The point is in the far field**, and so is every point farther away. -/
theorem VerifiedFarField.far (V : VerifiedFarField) {s : ℚ} (h : V.r ≤ s) :
    Antenna.farField V.D V.w ≤ s :=
  V.ok.2.trans h

end Englib.Cert
