/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.IndustrialBiotech.YieldBalance
public import Englib.IndustrialBiotech.YieldBalance

/-!
# Biomass yield certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedYieldBalance.reaches`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **All the substrate gives the target**, and no culture with substrate left gives more than all
of it. -/
theorem VerifiedYieldBalance.reaches (V : VerifiedYieldBalance) {S : ℚ} (hS : 0 ≤ S) :
    V.Xt ≤ YieldBalance.biomass V.X0 V.Y V.S0 0 ∧
      YieldBalance.biomass V.X0 V.Y V.S0 S ≤ YieldBalance.biomass V.X0 V.Y V.S0 0 :=
  ⟨V.ok.2, YieldBalance.biomass_le V.ok.1 hS⟩

end Englib.Cert
