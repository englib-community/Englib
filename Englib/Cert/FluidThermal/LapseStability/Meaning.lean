/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.FluidThermal.LapseStability
public import Englib.FluidThermal.Fluid.LapseRate

/-!
# Atmospheric stability certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedLapseStability.stable`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **A lifted parcel is never warmer than the air around it**, at every height above. -/
theorem VerifiedLapseStability.stable (V : VerifiedLapseStability) (T₀ : ℚ) {dz : ℚ} (hz : 0 < dz) :
    T₀ - LapseRate.dryAdiabatic V.g V.cp * dz ≤ T₀ - V.G * dz :=
  (LapseRate.stable_iff hz).2 V.ok.2

end Englib.Cert
