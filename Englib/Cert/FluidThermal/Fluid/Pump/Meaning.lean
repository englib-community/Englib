/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.FluidThermal.Fluid.Pump
public import Englib.FluidThermal.Fluid.Pump

/-!
# Pump certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedPump.flow_mem`.
* `Cert.VerifiedPump.power_le`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

open Fluid

/-- **The flow lies in the bracket**, given the evidence about the real curves. -/
theorem VerifiedPump.flow_mem (V : VerifiedPump) {h s : ℝ → ℝ} (e : V.pump.Evidence h s) {q : ℝ}
    (hq : 0 ≤ q) (ho : h q = s q) : V.pump.lo ≤ q ∧ q ≤ V.pump.hi :=
  Pump.flow_mem V.ok e hq ho

end Englib.Cert

namespace Englib.Cert

open Fluid

/-- The motor is strong enough, given the evidence about the real curves. -/
theorem VerifiedPump.power_le (V : VerifiedPump) {h s : ℝ → ℝ} (e : V.pump.Evidence h s)
    {q η : ℝ} (hq : 0 ≤ q) (ho : h q = s q) (hη : V.pump.efficiency ≤ η) (hH : 0 ≤ h q) :
    V.pump.weight * q * h q / η ≤ V.pump.motor :=
  Pump.power_le V.ok e (V.flow_mem e hq ho).1 (V.flow_mem e hq ho).2 hη hH

end Englib.Cert
