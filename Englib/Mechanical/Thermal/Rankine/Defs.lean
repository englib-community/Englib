/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Water.Entropy.Defs

/-!
# The steam (Rankine) cycle: net power, efficiency and the second law: definitions

The definitions of `Englib.Mechanical.Thermal.Rankine` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `401703`
-/

@[expose] public section

namespace Englib

namespace Rankine

open IF97 SteamBalance

/-- A steam cycle: boiler pressure (MPa), steam temperature, condenser temperature and feed
temperature after the pump (K), dryness at the turbine outlet, flow (kg/s). -/
structure Cycle where
  /-- Boiler pressure, MPa. -/
  pressure : Rat
  /-- Steam temperature at the turbine inlet, K. -/
  steamTemperature : Rat
  /-- Condenser temperature, K (on the saturation line). -/
  condenserTemperature : Rat
  /-- Dryness at the turbine outlet (share of steam by mass). -/
  dryness : Rat
  /-- Feed water temperature after the pump, K. -/
  feedTemperature : Rat
  /-- Water flow, kg/s. -/
  flow : Rat

namespace Cycle

variable (C : Cycle)

/-- Enthalpy of the feed water after the pump (region 1), kJ/kg. -/
def hFeed : Rat := rawEnthalpy1 C.pressure C.feedTemperature

/-- Enthalpy of the steam at the turbine inlet (region 2), kJ/kg. -/
def hSteam : Rat := rawEnthalpy2 C.pressure C.steamTemperature

/-- Heat power given to the water in the boiler, kW. -/
def heatIn : Rat := C.flow * (C.hSteam - C.hFeed)

/-- The turbine of the cycle (its power is not used here). -/
def turbine : WetTurbine :=
  ⟨C.pressure, C.steamTemperature, C.condenserTemperature, C.dryness, C.flow, 0⟩

/-- A lower bound of the net power per unit of flow, from the bounds of the wet enthalpies
(hints `pc`, `w` of `Wet.Box`). Over `Rat`, the model's `netLo` (`netLoQ_eq`). -/
def netLoQ (pc w : Rat) : Rat :=
  C.hSteam - C.hFeed -
    (Wet.center C.condenserTemperature C.dryness pc +
      Wet.errQ C.condenserTemperature C.dryness pc w)
    + (Wet.center C.condenserTemperature 0 pc - Wet.errQ C.condenserTemperature 0 pc w)

/-- **Exact test.** The hints: `bs` and `bf` for the steam and feed water (`Core.Water`), `lo`,
`hi`, `pc`, `w` for the wet steam (`Wet.Box`), `ki`, `k1`, `k2` for the logarithms, `n` terms of
the series. It asks: steam of region 2 at the turbine inlet, liquid of region 1 after the pump,
wet steam bounded at the condenser for the dryness `x` and for `0`, the boiler pressure above
the condenser's, a positive flow and heat; the second law in the turbine and in the pump; and
`minPower`, `minEfficiency` below what the bounds give.
Over `Rat`, the model's `Check` (`CheckQ_eq`). -/
def CheckQ (bs bf lo hi pc w : Rat) (ki k1 k2 : Int) (n : Nat)
    (minPower minEfficiency : Rat) : Prop :=
  Steam.Check C.pressure C.steamTemperature bs ∧ Liquid.Check C.pressure C.feedTemperature bf ∧
    Wet.Box C.condenserTemperature 0 lo hi pc w ∧ pc + w < C.pressure ∧ 0 < C.flow ∧
    0 < C.hSteam - C.hFeed ∧ C.turbine.SecondLawQ lo hi pc w ki k1 k2 n ∧
    Wet.entropyHiQ C.condenserTemperature 0 pc w k1 n ≤ rawEntropy1 C.pressure C.feedTemperature ∧
    minPower ≤ C.flow * C.netLoQ pc w ∧ minEfficiency * (C.hSteam - C.hFeed) ≤ C.netLoQ pc w

instance (bs bf lo hi pc w : Rat) (ki k1 k2 : Int) (n : Nat) (minPower minEfficiency : Rat) :
    Decidable (C.CheckQ bs bf lo hi pc w ki k1 k2 n minPower minEfficiency) := by
  unfold CheckQ; infer_instance

variable {C} {bs bf lo hi pc w : Rat} {ki k1 k2 : Int} {n : Nat} {minPower minEfficiency : Rat}

end Cycle

end Rankine

end Englib
