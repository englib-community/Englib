/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.FluidThermal.Heat.HeatExchanger
public import Englib.FluidThermal.Heat.HeatExchanger

/-!
# Heat exchanger certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedHeatExchanger.needed_le_heat`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

open Thermal

/-- **Enough heat**, for every conductance `G` at least the stated one. -/
theorem VerifiedHeatExchanger.needed_le_heat (V : VerifiedHeatExchanger) {G : ℝ}
    (hG : V.exchanger.conductance ≤ G) {h c : ℝ → ℝ}
    (e : Exchange V.exchanger.arrangement V.exchanger.hotFlow V.exchanger.coldFlow G h c)
    (hh : h 0 = V.exchanger.hot) (hc : c V.exchanger.arrangement.inlet = V.exchanger.cold) :
    V.needed ≤ V.exchanger.hotFlow * (h 0 - h 1) :=
  Exchanger.needed_le_heat V.ok hG e hh hc

end Englib.Cert
