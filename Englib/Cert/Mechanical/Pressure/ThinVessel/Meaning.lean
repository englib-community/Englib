/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Mechanical.Pressure.ThinVessel
public import Englib.Mechanical.Pressure.ThinVessel

/-!
# Pressure vessel certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedVessel.stresses_le`.
-/

@[expose] public section

open Englib.Cert

namespace Englib.Cert

/-- **The hoop and the axial stress are at most the allowable one.** -/
theorem VerifiedVessel.stresses_le (V : VerifiedVessel) :
    V.v.hoop ≤ V.allow ∧ V.v.axial ≤ V.allow :=
  V.v.stresses_le V.ok

end Englib.Cert
