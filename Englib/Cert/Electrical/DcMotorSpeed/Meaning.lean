/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Electrical.DcMotorSpeed
public import Englib.Electrical.Machines.DCMotor

/-!
# DC motor speed certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedDcMotorSpeed.speed_ge`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert


/-- **Every steady state under this torque turns at least at the speed claimed**, and its mechanical
power is at most `V² / (4 R)`. -/
theorem VerifiedDcMotorSpeed.speed_ge (V : VerifiedDcMotorSpeed) {I ω : ℚ}
    (h : DCMotor.IsSteady V.Vs V.R V.k I ω V.T) :
    V.w ≤ ω ∧ V.T * ω ≤ V.Vs ^ 2 / (4 * V.R) := by
  obtain ⟨hk, hR, hw⟩ := V.ok
  exact ⟨h.speed_eq hk.ne' ▸ hw, h.power_le hR⟩

end Englib.Cert
