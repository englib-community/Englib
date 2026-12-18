/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.Water.Balance
public import Englib.Core.Water.Entropy

/-!
# Boiler and turbine certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedBoiler.balance`.
* `Cert.VerifiedTurbine.entropy_le`.
* `Cert.VerifiedTurbine.balance`.
* `Cert.VerifiedWetTurbine.entropy_le`.
* `Cert.VerifiedWetTurbine.balance`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- The boiler check, in the model's words. -/
theorem VerifiedBoiler.ok' (V : VerifiedBoiler) : V.data.Check V.bf V.bs V.tol :=
  SteamBalance.Boiler.CheckQ_eq V.data _ _ _ ▸ V.ok

/-- **The heat matches the steam flow**, with the enthalpies of IAPWS-IF97. -/
theorem VerifiedBoiler.balance (V : VerifiedBoiler) :
    |V.data.flow * (IF97.enthalpy2 _ _ V.ok'.steam - IF97.enthalpy1 _ _ V.ok'.feed) - V.data.heat| ≤
      V.tol * V.data.heat :=
  V.ok'.balance

/-- The turbine check, in the model's words. -/
theorem VerifiedTurbine.ok' (V : VerifiedTurbine) : V.data.Check V.bi V.bo V.tol :=
  SteamBalance.Turbine.CheckQ_eq V.data _ _ _ ▸ V.ok

/-- The second-law check of the turbine, in the model's words. -/
theorem VerifiedTurbine.law' (V : VerifiedTurbine) : V.data.SecondLaw V.ki V.ko 40 :=
  SteamBalance.Turbine.SecondLawQ_eq V.data _ _ _ ▸ V.law

/-- **The entropy of the steam does not fall**: the turbine is physically possible. -/
theorem VerifiedTurbine.entropy_le (V : VerifiedTurbine) :
    IF97.entropy2 V.data.inPressure V.data.inTemperature ≤
      IF97.entropy2 V.data.outPressure V.data.outTemperature :=
  V.law'.le

/-- **The power matches the steam flow**, with the enthalpies of IAPWS-IF97. -/
theorem VerifiedTurbine.balance (V : VerifiedTurbine) :
    |V.data.flow * (IF97.enthalpy2 _ _ V.ok'.inlet - IF97.enthalpy2 _ _ V.ok'.outlet) -
      V.data.power| ≤ V.tol * V.data.power :=
  V.ok'.balance

/-- The wet turbine check, in the model's words. -/
theorem VerifiedWetTurbine.ok' (V : VerifiedWetTurbine) :
    V.data.Check V.bi V.lo V.hi V.pc V.w V.tol :=
  SteamBalance.WetTurbine.CheckQ_eq V.data _ _ _ _ _ _ ▸ V.ok

/-- The second-law check of the wet turbine, in the model's words. -/
theorem VerifiedWetTurbine.law' (V : VerifiedWetTurbine) :
    V.data.SecondLaw V.lo V.hi V.pc V.w V.ki V.k1 V.k2 40 :=
  SteamBalance.WetTurbine.SecondLawQ_eq V.data _ _ _ _ _ _ _ _ ▸ V.law

/-- **The entropy of the steam does not fall**: the turbine is physically possible. -/
theorem VerifiedWetTurbine.entropy_le (V : VerifiedWetTurbine) :
    IF97.entropy2 V.data.inPressure V.data.inTemperature ≤
      IF97.wetEntropy V.data.outTemperature V.data.outDryness :=
  V.law'.le

/-- **The power matches the steam flow**, with wet steam at the outlet. -/
theorem VerifiedWetTurbine.balance (V : VerifiedWetTurbine) :
    |(V.data.flow : ℝ) * (IF97.enthalpy2 _ _ V.ok'.inlet -
      IF97.wetEnthalpy V.data.outTemperature V.data.outDryness) - V.data.power| ≤
      V.tol * V.data.power :=
  V.ok'.balance

end Englib.Cert
