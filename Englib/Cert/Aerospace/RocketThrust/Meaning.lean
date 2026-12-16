/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Aerospace.RocketThrust
public import Englib.Aerospace.RocketThrust

/-!
# Rocket thrust certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedRocketThrust.thrust_ge`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The engine gives at least the thrust claimed** at this ambient pressure and every lower
one. -/
theorem VerifiedRocketThrust.thrust_ge (V : VerifiedRocketThrust) {p : ℚ} (h : p ≤ V.pa) :
    V.F ≤ RocketThrust.thrust V.m V.ve V.pe p V.Ae :=
  V.ok.2.trans (RocketThrust.thrust_anti V.ok.1 h)

end Englib.Cert
