/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.FluidThermal.ReverseOsmosis
public import Englib.Core.Constants
public import Englib.FluidThermal.Fluid.Osmosis

/-!
# Reverse osmosis flux certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedReverseOsmosis.flux_ge`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert


/-- **The flux is at least the claim**, at this pressure and any higher one. -/
theorem VerifiedReverseOsmosis.flux_ge (V : VerifiedReverseOsmosis) {p : ℚ} (h : V.dp ≤ p) :
    V.J ≤ Osmosis.permeate V.Aw p (Osmosis.pressure V.i V.c Constants.molarGas V.T) := by
  have h_V_ok := V.ok
  simp only [ReverseOsmosisCheck, Englib.Osmosis.permeateQ_eq,
      Englib.Osmosis.pressureQ_eq] at h_V_ok
  refine h_V_ok.2.trans ?_
  unfold Osmosis.permeate
  exact mul_le_mul_of_nonneg_left (by linarith) h_V_ok.1

end Englib.Cert
