/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Building.HeatLoss
public import Englib.Building.HeatLoss

/-!
# Heat loss certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedHeatLoss.loss_le`.
* `Cert.VerifiedHeatLoss.dew_le`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert


/-- **The heating is enough**, whenever it is no colder outside than `cold`. -/
theorem VerifiedHeatLoss.loss_le (V : VerifiedHeatLoss) {t : ℚ} (ht : V.house.cold ≤ t) :
    V.house.total t ≤ V.house.heating := Building.House.loss_le V.ok ht

end Englib.Cert

namespace Englib.Cert


/-- **Every inside surface is warm enough.** -/
theorem VerifiedHeatLoss.dew_le (V : VerifiedHeatLoss) {t : ℚ} (ht : V.house.cold ≤ t)
    {w : Building.Wall} (hm : w ∈ V.house.walls) :
    V.house.dew ≤ Building.surface V.house.room t w.resistance w.inside :=
  Building.House.dew_le V.ok ht hm

end Englib.Cert
