/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Nanotechnology.LaplacePressure
public import Englib.Nanotechnology.Laplace

/-!
# Laplace pressure certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedLaplacePressure.within`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The pressure jump is at most the value claimed**, for this radius and any larger. -/
theorem VerifiedLaplacePressure.within (V : VerifiedLaplacePressure) {r' : ℚ} (h : V.r ≤ r') :
    Laplace.pressure V.gam r' ≤ V.p :=
  (Laplace.pressure_anti V.ok.1 V.ok.2.1 h).trans V.ok.2.2

end Englib.Cert
