/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Maritime.FuelRange
public import Englib.Maritime.Endurance

/-!
# Fuel range certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedFuelRange.reaches`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The ship goes at least the distance claimed**, and so burning less. -/
theorem VerifiedFuelRange.reaches (V : VerifiedFuelRange) {c' : ℚ} (h0 : 0 < c') (h : c' ≤ V.c) :
    V.D ≤ Endurance.range V.v V.F c' :=
  V.ok.2.2.trans (Endurance.range_anti V.ok.1 h0 h)

end Englib.Cert
