/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Electronics.SolarEfficiency
public import Englib.Electronics.SolarCell

/-!
# Solar cell efficiency certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedSolarEfficiency.efficient`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The cell is at least as efficient as claimed**, with a fill factor at most 1. -/
theorem VerifiedSolarEfficiency.efficient (V : VerifiedSolarEfficiency) :
    V.eta ≤ SolarCell.efficiency V.Pm V.G V.A ∧ SolarCell.fillFactor V.Pm V.Voc V.Isc ≤ 1 :=
  ⟨V.ok.2.2.2, SolarCell.fillFactor_le_one V.ok.1 V.ok.2.1⟩

end Englib.Cert
