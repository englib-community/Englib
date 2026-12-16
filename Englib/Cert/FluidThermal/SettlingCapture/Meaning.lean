/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.FluidThermal.SettlingCapture
public import Englib.FluidThermal.Fluid.Settling

/-!
# Settling tank capture certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedSettlingCapture.caught`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert


/-- **The particle is caught**: whatever speed balances its weight and drag, it reaches the floor
before the end of the tank. -/
theorem VerifiedSettlingCapture.caught (V : VerifiedSettlingCapture) {v : ℚ}
    (h : Settling.IsSteady V.rho V.g V.mu V.d v) : V.H / v ≤ V.L / V.u := by
  obtain ⟨hm, hd, hL, hu, hg, hc⟩ := V.ok
  have hv := h.speed hm hd
  have hv0 : 0 < v := by rw [hv]; positivity
  rw [Settling.caught hL hu hv0, hv]
  exact hc

end Englib.Cert
