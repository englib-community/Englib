/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Electrical.Power.Photovoltaic
public import Englib.Electrical.Power.Photovoltaic

/-!
# Solar string certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedPVString.safe`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert


/-- **At any temperature from `tmin` up, the string stays below the limit.** -/
theorem VerifiedPVString.safe (V : VerifiedPVString) {T : ℚ} (hT : V.tmin ≤ T) :
    (V.n : ℚ) * Photovoltaic.voc V.voc V.β V.tref T ≤ V.vmax :=
  le_trans (mul_le_mul_of_nonneg_left (Photovoltaic.voc_anti V.ok.1 V.ok.2.1 hT)
    (Nat.cast_nonneg _)) V.ok.2.2

end Englib.Cert
