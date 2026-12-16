/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.OtherEngineering.DrawbarPower
public import Englib.OtherEngineering.Tractive

/-!
# Drawbar power certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedDrawbarPower.enough`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The engine is enough**, and so is the drawbar power it delivers. -/
theorem VerifiedDrawbarPower.enough (V : VerifiedDrawbarPower) :
    Tractive.engine V.F V.v V.eta ≤ V.P ∧ Tractive.drawbar V.F V.v ≤ V.P := by
  obtain ⟨hP, hη, h1, hle⟩ := V.ok
  exact ⟨hle, (Tractive.drawbar_le_engine hP hη h1).trans hle⟩

end Englib.Cert
