/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Automotive.RoadLoad
public import Englib.Automotive.RoadLoad

/-!
# Road power certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedRoadPower.power_le`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The power needed is at most the power available**, at every speed `w` from 0 to the one
given. -/
theorem VerifiedRoadPower.power_le (V : VerifiedRoadPower) {w : ℚ} (h0 : 0 ≤ w) (hw : w ≤ V.v) :
    RoadLoad.power V.f V.m V.g V.q w ≤ V.P :=
  (RoadLoad.power_mono V.ok.1 V.ok.2.1 h0 hw).trans V.ok.2.2.2

end Englib.Cert
