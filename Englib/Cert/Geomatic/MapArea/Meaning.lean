/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Geomatic.MapArea
public import Englib.Geomatic.Scale

/-!
# Map area certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedMapArea.area_mem`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The ground rectangle has an area in the range.** -/
theorem VerifiedMapArea.area_mem (V : VerifiedMapArea) :
    V.lo ≤ Scale.ground V.S V.a * Scale.ground V.S V.b ∧
      Scale.ground V.S V.a * Scale.ground V.S V.b ≤ V.hi := by
  rw [Scale.area_scale]
  exact V.ok

end Englib.Cert
