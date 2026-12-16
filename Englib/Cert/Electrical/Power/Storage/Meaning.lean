/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Electrical.Power.Storage
public import Englib.Electrical.Power.Storage

/-!
# Storage certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedStorage.supplied`.
* `Cert.VerifiedStorage.level_mem`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The demand is met at every step**, if the forecasts are cautious. -/
theorem VerifiedStorage.supplied (V : VerifiedStorage) {h : Storage.Hour}
    (hm : h ∈ V.plant.hours) {sun need : ℚ} (hs : h.solar ≤ sun) (hn : need ≤ h.demand) :
    need + h.charge ≤ sun + h.bought + h.discharge := Storage.Plant.supplied V.ok hm hs hn

end Englib.Cert

namespace Englib.Cert

/-- **Never below the reserve, never overfull.** -/
theorem VerifiedStorage.level_mem (V : VerifiedStorage) (m : ℕ) :
    V.plant.reserve ≤ V.plant.after m ∧ V.plant.after m ≤ V.plant.capacity :=
  Storage.Plant.level_mem V.ok m

end Englib.Cert
