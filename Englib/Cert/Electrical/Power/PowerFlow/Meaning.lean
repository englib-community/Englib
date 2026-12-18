/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Electrical.Power.PowerFlow
public import Englib.Electrical.Power.PowerFlow
public import Englib.Cert.Core.Equations.Systems.Meaning
public import Englib.Cert.Electrical.Power.ACGrid.Meaning

/-!
# AC power-flow certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedPowerFlow.existsUnique`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert


/-- **Exactly one solution in the box, for every given values in their ranges.** -/
theorem VerifiedPowerFlow.existsUnique (V : VerifiedPowerFlow) {p : ℕ → ℝ} (hp : V.sys.InP p) :
    ∃! x : Fin (2 * V.n) → ℝ, V.sys.InX x ∧
      PowerFlow.Solves V.grid V.kind (PowerFlow.stateOf x) p := by
  have h_V_hF := V.hF
  rw [show PowerFlow.equationsQ V.grid V.kind = PowerFlow.equations V.grid V.kind from
    funext (PowerFlow.equationsQ_eq V.grid V.kind)] at h_V_hF
  have h_V_ok := V.ok
  simp only [Englib.Krawczyk.System.checkQ_eq] at h_V_ok
  exact PowerFlow.existsUnique_of_check h_V_hF h_V_ok hp

end Englib.Cert
