/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Water.Wet.Defs

/-!
# Energy balances with water and steam: definitions

The definitions of `Englib.Core.Water.Balance` (see there for what they mean), without its theorems,
so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace SteamBalance

open IF97

/-- Enthalpy gained by heating liquid water at `(pf, Tf)` into steam at `(ps, Ts)`, kJ/kg. -/
def gain (pf Tf ps Ts : Rat) : Rat := rawEnthalpy2 ps Ts - rawEnthalpy1 pf Tf

/-- Enthalpy given up by steam expanding from `(pi, Ti)` to `(po, To)`, kJ/kg. -/
def drop (pi Ti po To : Rat) : Rat := rawEnthalpy2 pi Ti - rawEnthalpy2 po To

/-- A boiler, or the water side of a steam generator, in steady state. -/
structure Boiler where
  /-- Pressure of the feed water, MPa. -/
  feedPressure : Rat
  /-- Temperature of the feed water, K. -/
  feedTemperature : Rat
  /-- Pressure of the steam, MPa. -/
  steamPressure : Rat
  /-- Temperature of the steam, K. -/
  steamTemperature : Rat
  /-- Steam flow, kg/s. -/
  flow : Rat
  /-- Heat power given to the water, kW. -/
  heat : Rat

namespace Boiler

variable (B : Boiler)

/-- Enthalpy gained by each kilogram. -/
def gain : Rat :=
  SteamBalance.gain B.feedPressure B.feedTemperature B.steamPressure B.steamTemperature

variable {B} {bf bs tol : Rat}

end Boiler

/-- A turbine (or a group of stages) in steady state. -/
structure Turbine where
  /-- Inlet pressure, MPa. -/
  inPressure : Rat
  /-- Inlet temperature, K. -/
  inTemperature : Rat
  /-- Outlet pressure, MPa. -/
  outPressure : Rat
  /-- Outlet temperature, K. -/
  outTemperature : Rat
  /-- Steam flow, kg/s. -/
  flow : Rat
  /-- Power given to the shaft, kW. -/
  power : Rat

namespace Turbine

variable (U : Turbine)

/-- Enthalpy given up by each kilogram. -/
def drop : Rat := SteamBalance.drop U.inPressure U.inTemperature U.outPressure U.outTemperature

variable {U} {bi bo tol : Rat}

end Turbine

/-- A turbine whose outlet is wet steam at the temperature `outTemperature` with the dryness
`outDryness`; its pressure is the saturation pressure. -/
structure WetTurbine where
  /-- Inlet pressure, MPa. -/
  inPressure : Rat
  /-- Inlet temperature, K. -/
  inTemperature : Rat
  /-- Outlet temperature, K (on the saturation line). -/
  outTemperature : Rat
  /-- Outlet dryness (share of steam by mass). -/
  outDryness : Rat
  /-- Steam flow, kg/s. -/
  flow : Rat
  /-- Power given to the shaft, kW. -/
  power : Rat

namespace WetTurbine

variable (U : WetTurbine)

/-- Power that the steam gives if the outlet enthalpy is `h`. -/
def powerAt (h : Rat) : Rat := U.flow * (rawEnthalpy2 U.inPressure U.inTemperature - h)

variable {U} {bi lo hi pc w tol : Rat}

end WetTurbine

end SteamBalance

end Englib

namespace Englib

namespace SteamBalance

open IF97

namespace Boiler

variable (B : Boiler)

/-- **Exact check**, with a relative tolerance `tol`. `bf` and `bs` are the hints of `Core.Water`:
`bf ^ 4` at most the feed pressure, `bs ^ 4` at least the steam pressure.
Over `Rat`, the model's `Check` (`CheckQ_eq`). -/
def CheckQ (bf bs tol : Rat) : Prop :=
  Liquid.Check B.feedPressure B.feedTemperature bf ∧
    Steam.Check B.steamPressure B.steamTemperature bs ∧ 0 < B.gain ∧ 0 < B.heat ∧
    0 ≤ tol ∧ (B.flow * B.gain - B.heat).abs ≤ tol * B.heat

instance decidableCheckQ (bf bs tol : Rat) : Decidable (B.CheckQ bf bs tol) := by
  unfold CheckQ; infer_instance

variable {B} {bf bs tol : Rat}

end Boiler

namespace Turbine

variable (U : Turbine)

/-- **Exact check**: both ends are steam of region 2, the pressure falls, and the power matches.
Over `Rat`, the model's `Check` (`CheckQ_eq`). -/
def CheckQ (bi bo tol : Rat) : Prop :=
  Steam.Check U.inPressure U.inTemperature bi ∧ Steam.Check U.outPressure U.outTemperature bo ∧
    U.outPressure < U.inPressure ∧ 0 ≤ U.flow ∧ 0 ≤ tol ∧
    (U.flow * U.drop - U.power).abs ≤ tol * U.power

instance decidableCheckQ (bi bo tol : Rat) : Decidable (U.CheckQ bi bo tol) := by
  unfold CheckQ; infer_instance

variable {U} {bi bo tol : Rat}

end Turbine

namespace WetTurbine

variable (U : WetTurbine)

/-- **Exact check**: the inlet is steam of region 2; the outlet is wet steam bounded by
`Wet.Box` (hints `lo`, `hi`, `pc`, `w`), at a lower pressure; the power matches at both ends of
the bounds. Over `Rat`, the model's `Check` (`CheckQ_eq`); written by hand. -/
def CheckQ (bi lo hi pc w tol : Rat) : Prop :=
  Steam.Check U.inPressure U.inTemperature bi ∧
    Wet.Box U.outTemperature U.outDryness lo hi pc w ∧ pc + w < U.inPressure ∧ 0 ≤ U.flow ∧
    0 ≤ tol ∧
    (U.powerAt (Wet.center U.outTemperature U.outDryness pc -
      Wet.errQ U.outTemperature U.outDryness pc w) - U.power).abs ≤ tol * U.power ∧
    (U.powerAt (Wet.center U.outTemperature U.outDryness pc +
      Wet.errQ U.outTemperature U.outDryness pc w) - U.power).abs ≤ tol * U.power

instance decidableCheckQ (bi lo hi pc w tol : Rat) : Decidable (U.CheckQ bi lo hi pc w tol) := by
  unfold CheckQ; infer_instance

end WetTurbine

end SteamBalance

end Englib
