/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Maritime.Cushion
public import Englib.Maritime.Submersible

/-!
# Hovercraft cushion certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedCushion.pressure_le`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The cushion carries the weight within the pressure**, with this area and any larger one. -/
theorem VerifiedCushion.pressure_le (V : VerifiedCushion) {A' : ℚ} (h : V.A ≤ A') :
    Submersible.cushion V.W A' ≤ V.p :=
  (Submersible.cushion_anti V.ok.1 V.ok.2.1 h).trans V.ok.2.2

end Englib.Cert
