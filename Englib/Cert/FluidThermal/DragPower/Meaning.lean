/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.FluidThermal.DragPower
public import Englib.FluidThermal.Fluid.Drag

/-!
# Drag power certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedDragPower.power_le`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert


/-- **The drag takes at most the power claimed**, at this speed and any lower one. -/
theorem VerifiedDragPower.power_le (V : VerifiedDragPower) {w : ℚ} (h0 : 0 ≤ w) (h : w ≤ V.v) :
    Drag.power V.rho V.Cd V.A w ≤ V.Pmax := by
  have h_V_ok := V.ok
  simp only [DragPowerCheck, Englib.Drag.powerQ_eq] at h_V_ok
  obtain ⟨hr, hc, hA, -, hp⟩ := h_V_ok
  refine le_trans ?_ hp
  unfold Drag.power Drag.force
  have hk : 0 ≤ V.rho * V.Cd * V.A := mul_nonneg (mul_nonneg hr hc) hA
  have h3 : w ^ 2 * w ≤ V.v ^ 2 * V.v :=
    mul_le_mul (pow_le_pow_left₀ h0 h 2) h h0 (sq_nonneg _)
  have := mul_le_mul_of_nonneg_left h3 hk
  nlinarith

end Englib.Cert
