/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Electrical.PlateCapacitor
public import Englib.Electrical.Electromagnetics

/-!
# Plate capacitor certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedPlateCapacitor.holds`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The plates hold at least the capacitance claimed**; half the gap doubles it. -/
theorem VerifiedPlateCapacitor.holds (V : VerifiedPlateCapacitor) :
    V.C ≤ Electromagnetics.plate V.eps V.A V.d ∧
      Electromagnetics.plate V.eps V.A (V.d / 2) = 2 * Electromagnetics.plate V.eps V.A V.d :=
  ⟨V.ok.2, Electromagnetics.plate_gap _ _ _⟩

end Englib.Cert
