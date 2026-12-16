/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.Water.Balance
public import Englib.Mechanical.Thermal.Rankine

/-!
# Steam cycle certificates (JSON)

A `rankine-cycle` certificate claims that a steam cycle (`Englib.Mechanical.Thermal.Rankine`)
gives at least a net power and an efficiency, with the water and steam values of IAPWS-IF97,
and that its turbine and pump obey the second law:

```json
{ "kind": "rankine-cycle", "pressure": {...}, "steamTemperature": {...},
  "condenserTemperature": {...}, "dryness": {...}, "feedTemperature": {...}, "flow": {...},
  "minPower": {...}, "minEfficiency": {...} }
```

Units: MPa, K, kg/s, kW; the efficiency is a fraction (0.3 for 30%).

## Main definitions

* `Cert.RankineLit`, `Cert.VerifiedRankine`, `Cert.verifyRankineJson`.

## Main statements

* `Cert.VerifiedRankine.power_le`, `efficiency_le`, `turbine_entropy`, `pump_entropy`.

## Tags

certificate, JSON, Rankine cycle, steam power plant
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) steam cycle certificate. -/
structure RankineLit where
  /-- `"rankine-cycle"`. -/
  kind : String
  /-- Boiler pressure, MPa. -/
  pressure : RatLit
  /-- Steam temperature at the turbine inlet, K. -/
  steamTemperature : RatLit
  /-- Condenser temperature, K. -/
  condenserTemperature : RatLit
  /-- Dryness at the turbine outlet, from 0 to 1. -/
  dryness : RatLit
  /-- Feed water temperature after the pump, K. -/
  feedTemperature : RatLit
  /-- Water flow, kg/s. -/
  flow : RatLit
  /-- Smallest net power claimed, kW. -/
  minPower : RatLit
  /-- Smallest efficiency claimed (a fraction). -/
  minEfficiency : RatLit
  deriving FromJson, ToJson, Repr

/-- The number of terms of the logarithm series used by the checker. -/
def rankineTerms : ℕ := 40

/-- A verified steam cycle certificate. -/
structure VerifiedRankine where
  /-- The cycle. -/
  C : Rankine.Cycle
  /-- Hints. -/
  bs : ℚ
  /-- Hints. -/
  bf : ℚ
  /-- Hints. -/
  lo : ℚ
  /-- Hints. -/
  hi : ℚ
  /-- Hints. -/
  pc : ℚ
  /-- Hints. -/
  w : ℚ
  /-- Hints for the logarithms. -/
  ki : ℤ
  /-- Hints for the logarithms. -/
  k1 : ℤ
  /-- Hints for the logarithms. -/
  k2 : ℤ
  /-- The net power claimed, kW. -/
  minPower : ℚ
  /-- The efficiency claimed. -/
  minEfficiency : ℚ
  /-- **Proof** of the check. -/
  ok : C.Check bs bf lo hi pc w ki k1 k2 rankineTerms minPower minEfficiency

/-- **The net power is at least the one claimed.** -/
theorem VerifiedRankine.power_le (V : VerifiedRankine) : (V.minPower : ℝ) ≤ V.C.netPower :=
  V.ok.power_le

/-- **The efficiency is at least the one claimed.** -/
theorem VerifiedRankine.efficiency_le (V : VerifiedRankine) :
    (V.minEfficiency : ℝ) ≤ V.C.netPower / V.C.heatIn :=
  V.ok.efficiency_le

/-- **Second law in the turbine.** -/
theorem VerifiedRankine.turbine_entropy (V : VerifiedRankine) :
    IF97.entropy2 V.C.pressure V.C.steamTemperature ≤
      IF97.wetEntropy V.C.condenserTemperature V.C.dryness :=
  V.ok.turbine_entropy

/-- **Second law in the pump.** -/
theorem VerifiedRankine.pump_entropy (V : VerifiedRankine) :
    IF97.wetEntropy V.C.condenserTemperature 0 ≤
      IF97.entropy1 V.C.pressure V.C.feedTemperature :=
  V.ok.pump_entropy

/-- Validate a raw steam cycle certificate. -/
def verifyRankine (c : RankineLit) : Except String VerifiedRankine := do
  unless c.kind = "rankine-cycle" do
    throw s!"kind: expected \"rankine-cycle\", got \"{c.kind}\""
  checkVector "data" #[c.pressure, c.steamTemperature, c.condenserTemperature, c.dryness,
    c.feedTemperature, c.flow, c.minPower, c.minEfficiency] 8
  let C : Rankine.Cycle := ⟨c.pressure.toRat, c.steamTemperature.toRat,
    c.condenserTemperature.toRat, c.dryness.toRat, c.feedTemperature.toRat, c.flow.toRat⟩
  let mp := c.minPower.toRat
  let me := c.minEfficiency.toRat
  let bs := (fourthRoot C.pressure 60).2
  let bf := (fourthRoot C.pressure 60).1
  let (lo, hi, pc, w) := wetHints C.condenserTemperature
  let ki := LogBounds.choose C.pressure
  let k1 := LogBounds.choose (pc - w)
  let k2 := LogBounds.choose (pc + w)
  if h : C.Check bs bf lo hi pc w ki k1 k2 rankineTerms mp me then
    pure ⟨C, bs, bf, lo, hi, pc, w, ki, k1, k2, mp, me, h⟩
  else
    unless decide (IF97.Steam.Check C.pressure C.steamTemperature bs) do
      throw "turbine inlet: not steam of region 2 of IAPWS-IF97 at this pressure and \
        temperature (it may be liquid or too hot)"
    unless decide (IF97.Liquid.Check C.pressure C.feedTemperature bf) do
      throw "feed water: not liquid water of region 1 of IAPWS-IF97 at this pressure and \
        temperature"
    unless decide (IF97.Wet.Box C.condenserTemperature C.dryness lo hi pc w ∧
        IF97.Wet.Box C.condenserTemperature 0 lo hi pc w) do
      throw "condenser: wet steam needs 273.15 K to 623.15 K and a dryness from 0 to 1"
    unless decide (pc + w < C.pressure) do
      throw s!"pressure: the boiler pressure {showShort C.pressure} MPa is not above the \
        condenser's saturation pressure (about {showShort pc} MPa)"
    unless decide (0 < C.flow) do throw "flow: must be positive"
    unless decide (0 < C.hSteam - C.hFeed) do
      throw "boiler: the steam must hold more energy than the feed water"
    unless decide (C.turbine.SecondLaw lo hi pc w ki k1 k2 rankineTerms) do
      throw "turbine: the entropy of the steam would fall (or is too close to call): no \
        turbine can give this outlet without exchanging heat. Raise the dryness at the outlet"
    unless decide (IF97.Wet.entropyHi C.condenserTemperature 0 pc w k1 rankineTerms ≤
        IF97.rawEntropy1 C.pressure C.feedTemperature) do
      throw "pump: the entropy of the water would fall (or is too close to call): no pump can \
        give this feed temperature. Raise the feed temperature a little (a real pump warms \
        the water)"
    let net := C.flow * C.netLo pc w
    unless decide (mp ≤ net) do
      throw s!"net power: the cycle is only shown to give {showShort net} kW, below the \
        {showShort mp} kW claimed{beyondText mp net}"
    let eff := C.netLo pc w / (C.hSteam - C.hFeed)
    throw s!"efficiency: the cycle is only shown to reach {showShort eff}, below the \
      {showShort me} claimed"

/-- Parse a JSON string and `verifyRankine` it. -/
def verifyRankineJson (s : String) : Except String VerifiedRankine := do
  let j ← Json.parse s
  let c ← fromJson? (α := RankineLit) j
  verifyRankine c

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.MechanicalThermalRankine

open Englib.Run Englib.Cert

/-- Checks `rankine-cycle` certificates. -/
def checkRankine : KindCheck := .simple fun contents => do
  let V ← verifyRankineJson contents
  let net := V.C.flow * V.C.netLo V.pc V.w
  let eff := V.C.netLo V.pc V.w / (V.C.hSteam - V.C.hFeed)
  pure ("cycle-ok",
    s!"  (net power at least {showShort net} kW, efficiency at least {showShort eff}, " ++
      s!"heat in {showShort V.C.heatIn} kW; second law in turbine and pump; ",
    ["the states measured or computed (pressures, temperatures, dryness, flow)",
      "pressure drops, heat losses and auxiliaries, not modelled"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "rankine-cycle", check := checkRankine,
    help :=
      "  kind = rankine-cycle: a steam cycle gives at least a net power and an efficiency,\n" ++
      "                          with IAPWS-IF97, and obeys the second law\n" }]

end Englib.Cert.Kinds.MechanicalThermalRankine
