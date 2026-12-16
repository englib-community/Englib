/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Mechanical.BetzLimit
public import Englib.Mechanical.Wind.Betz

/-!
# Wind turbine power plausibility certificates: what a verified one means

The theorem about `Cert.VerifiedBetzLimit` that needs the model (`Englib.Mechanical.Wind.Betz`,
which uses Mathlib), apart from the checker so that the checker runs without Mathlib.

## Main statements

* `Cert.VerifiedBetzLimit.plausible`: **the claim is not above the Betz limit**.

## Tags

certificate, Betz limit, wind turbine, power
-/

@[expose] public section

namespace Englib.Cert

/-- **The claim is not above the Betz limit**, which bounds every ideal turbine with these data. -/
theorem VerifiedBetzLimit.plausible (V : VerifiedBetzLimit) :
    V.P ≤ 16 / 27 * (V.rho * V.A * V.v ^ 3 / 2) ∧
      ∀ w : Wind.Turbine ℚ, w.density = V.rho → w.area = V.A → w.before = V.v →
        w.power ≤ 16 / 27 * (V.rho * V.A * V.v ^ 3 / 2) := by
  refine ⟨V.ok, fun w hd ha hb => ?_⟩
  have := w.power_le
  rwa [hd, ha, hb] at this

end Englib.Cert
