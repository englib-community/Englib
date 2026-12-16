/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Aerospace.EclipseBattery
public import Englib.Aerospace.EclipseBattery

/-!
# Eclipse battery certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedEclipseBattery.covers`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The battery holds the energy needed.** -/
theorem VerifiedEclipseBattery.covers (V : VerifiedEclipseBattery) :
    EclipseBattery.needed V.P V.t V.d V.eta ≤ V.C :=
  (EclipseBattery.covers_iff V.ok.1 V.ok.2.1).2 V.ok.2.2

end Englib.Cert
