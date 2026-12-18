/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Mechanical.Thermal.Rankine
public import Englib.Mechanical.Thermal.Rankine

/-!
# Steam cycle certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedRankine.power_le`.
* `Cert.VerifiedRankine.efficiency_le`.
* `Cert.VerifiedRankine.turbine_entropy`.
* `Cert.VerifiedRankine.pump_entropy`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- The check, in the model's words. -/
theorem VerifiedRankine.ok' (V : VerifiedRankine) :
    V.C.Check V.bs V.bf V.lo V.hi V.pc V.w V.ki V.k1 V.k2 rankineTerms V.minPower
      V.minEfficiency :=
  Rankine.Cycle.CheckQ_eq V.C _ _ _ _ _ _ _ _ _ _ _ _ ▸ V.ok

/-- **The net power is at least the one claimed.** -/
theorem VerifiedRankine.power_le (V : VerifiedRankine) : (V.minPower : ℝ) ≤ V.C.netPower :=
  V.ok'.power_le

/-- **The efficiency is at least the one claimed.** -/
theorem VerifiedRankine.efficiency_le (V : VerifiedRankine) :
    (V.minEfficiency : ℝ) ≤ V.C.netPower / V.C.heatIn :=
  V.ok'.efficiency_le

/-- **Second law in the turbine.** -/
theorem VerifiedRankine.turbine_entropy (V : VerifiedRankine) :
    IF97.entropy2 V.C.pressure V.C.steamTemperature ≤
      IF97.wetEntropy V.C.condenserTemperature V.C.dryness :=
  V.ok'.turbine_entropy

/-- **Second law in the pump.** -/
theorem VerifiedRankine.pump_entropy (V : VerifiedRankine) :
    IF97.wetEntropy V.C.condenserTemperature 0 ≤
      IF97.entropy1 V.C.pressure V.C.feedTemperature :=
  V.ok'.pump_entropy

end Englib.Cert
