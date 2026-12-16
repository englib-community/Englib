/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Aerospace.ThinWall
public import Englib.Aerospace.ThinWall

/-!
# Torsion box certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedTorsionBox.torque_le`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- The torque is at most `2 A t τa`. -/
theorem VerifiedTorsionBox.torque_le (V : VerifiedTorsionBox) : V.T ≤ 2 * V.A * V.t * V.τa :=
  (ThinWall.stress_le_iff V.ok.1 V.ok.2.1).1 V.ok.2.2

end Englib.Cert
