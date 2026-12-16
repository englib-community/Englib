/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Electrical.LoadPower
public import Englib.Electrical.Circuits.MaxPower

/-!
# Load power certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedLoadPower.power_ge`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The load gets at least the power claimed**, and the claim is at most `V² / (4 r)`. -/
theorem VerifiedLoadPower.power_ge (V : VerifiedLoadPower) :
    V.P ≤ MaxPower.power V.Vs V.r V.R ∧ V.P ≤ V.Vs ^ 2 / (4 * V.r) := by
  obtain ⟨hr, hR, hP⟩ := V.ok
  exact ⟨hP, hP.trans (MaxPower.power_le hr hR)⟩

end Englib.Cert
