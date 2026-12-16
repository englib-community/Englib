/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Resources.Nuclear.Containment
public import Englib.Resources.Nuclear.Containment

/-!
# Containment certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedContainment.real_le_design`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

open Nuclear

/-- **Within the design pressure**, for any smaller release and temperature. -/
theorem VerifiedContainment.real_le_design (V : VerifiedContainment) {m T real : ℚ}
    (hm : 0 ≤ m) (hT : 0 ≤ T) (hmM : m ≤ V.steam) (hTT : T ≤ V.temperature)
    (hreal : Validity.InHull V.tests V.use → real ≤ V.containment.pressure m T) :
    real ≤ V.design :=
  Containment.real_le_design V.ok hm hT hmM hTT hreal

end Englib.Cert
