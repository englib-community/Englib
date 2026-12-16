/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Building.RainHarvest
public import Englib.Building.RainHarvest

/-!
# Rainwater harvesting certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedRainHarvest.meets`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The roof collects at least the demand**, and so does any larger one. -/
theorem VerifiedRainHarvest.meets (V : VerifiedRainHarvest) {A' : ℚ} (h : V.A ≤ A') :
    V.D ≤ RainHarvest.collected V.c A' V.R :=
  V.ok.2.trans (RainHarvest.collected_mono V.ok.1 h)

end Englib.Cert
