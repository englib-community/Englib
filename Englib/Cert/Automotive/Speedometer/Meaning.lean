/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Automotive.Speedometer
public import Englib.Automotive.Tyre

/-!
# Speedometer error certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedSpeedometer.true_le`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The true speed is at most the limit** whenever the speedometer shows at most `v`. -/
theorem VerifiedSpeedometer.true_le (V : VerifiedSpeedometer) {w : ℚ} (hw : w ≤ V.v) :
    Tyre.trueSpeed w V.D V.D2 ≤ V.vmax := by
  obtain ⟨-, hD, hD2, h⟩ := V.ok
  refine le_trans ?_ h
  unfold Tyre.trueSpeed
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hw hD2) hD.le

end Englib.Cert
