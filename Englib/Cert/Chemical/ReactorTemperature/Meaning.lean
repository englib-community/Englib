/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Chemical.ReactorTemperature
public import Englib.Chemical.HotReactor

/-!
# Cooled reactor temperature certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedReactorTemperature.temperature_le`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert


/-- **Every steady state with these data is at most at the temperature claimed.** -/
theorem VerifiedReactorTemperature.temperature_le (V : VerifiedReactorTemperature) {T : ℝ}
    (h : HotReactor.IsSteady (V.T0 : ℝ) V.Tc V.J V.u V.X T) : T ≤ V.Tmax := by
  obtain ⟨hu, hle⟩ := V.ok
  have hu' : (0 : ℝ) ≤ V.u := by exact_mod_cast hu
  rw [h.temperature_eq (by linarith)]
  have h2 : (((V.T0 + V.u * V.Tc + V.J * V.X) / (1 + V.u) : ℚ) : ℝ) ≤ (V.Tmax : ℝ) := by
    exact_mod_cast hle
  push_cast at h2
  exact h2

end Englib.Cert
