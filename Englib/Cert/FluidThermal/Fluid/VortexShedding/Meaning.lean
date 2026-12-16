/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.FluidThermal.Fluid.VortexShedding
public import Englib.FluidThermal.Fluid.VortexShedding

/-!
# Vortex shedding certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedVortex.frequency_le`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert


/-- **At every wind speed `u ≤ U`, the shedding frequency times the margin is at most the
natural frequency.** -/
theorem VerifiedVortex.frequency_le (V : VerifiedVortex) {u : ℚ} (hu : u ≤ V.U) :
    V.k * VortexShedding.frequency V.St u V.D ≤ V.fn := by
  have h_V_ok := V.ok
  simp only [VortexCheck, Englib.VortexShedding.criticalSpeedQ_eq] at h_V_ok
  obtain ⟨hS, hD, -, hk, h⟩ := h_V_ok
  have hk0 : 0 ≤ V.k := by linarith
  have a : V.k * u ≤ V.fn * V.D / V.St :=
    (mul_le_mul_of_nonneg_left hu hk0).trans (by simpa [VortexShedding.criticalSpeed] using h)
  unfold VortexShedding.frequency
  rw [le_div_iff₀ hS] at a
  rw [mul_div_assoc', div_le_iff₀ hD]
  linarith

end Englib.Cert
