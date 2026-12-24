/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.IndustrialBiotech.YieldBalance.Defs

/-!
# Biomass yield certificates (JSON)

A `yield-balance` certificate claims that a culture can reach a biomass from its substrate
(`Englib.IndustrialBiotech.YieldBalance`): with the yield `Y`, using all the substrate gives `X₀ + Y
S₀`, and no culture with substrate left gives more.

```json
{ "kind": "yield-balance", "initialBiomass": {...}, "yield": {...}, "substrate": {...}, "target":
  {...} }
```

Units: g/L, g/g.

## Main definitions

* `Cert.YieldBalanceLit`, `Cert.VerifiedYieldBalance`, `Cert.verifyYieldBalanceJson`.

## Main statements

* `Cert.VerifiedYieldBalance.reaches` (in `Englib.Cert.IndustrialBiotech.YieldBalance.Meaning`):
  **all the substrate gives the target**.

## Tags

certificate, JSON, yield coefficient, biomass, fermentation
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure YieldBalanceLit where
  /-- Must be `"yield-balance"`. -/
  kind : String
  /-- Initial biomass (g/L). -/
  initialBiomass : RatLit
  /-- Yield (g biomass / g substrate). -/
  yield : RatLit
  /-- Substrate fed (g/L). -/
  substrate : RatLit
  /-- Biomass aimed at (g/L). -/
  target : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: a yield not negative and the biomass from all the substrate at least the target. -/
def YieldBalanceCheck (X0 Y S0 Xt : Rat) : Prop :=
  0 ≤ Y ∧ Xt ≤ YieldBalance.biomassQ X0 Y S0 0

instance (X0 Y S0 Xt : Rat) : Decidable (YieldBalanceCheck X0 Y S0 Xt) := by
  unfold YieldBalanceCheck; infer_instance

/-- A verified `yield-balance` certificate. -/
structure VerifiedYieldBalance where
  /-- Initial biomass (g/L). -/
  X0 : Rat
  /-- Yield (g biomass / g substrate). -/
  Y : Rat
  /-- Substrate fed (g/L). -/
  S0 : Rat
  /-- Biomass aimed at (g/L). -/
  Xt : Rat
  /-- **Proof** of the check. -/
  ok : YieldBalanceCheck X0 Y S0 Xt

/-- Validate a raw `yield-balance` certificate. -/
def verifyYieldBalance (cert : YieldBalanceLit) : Except String VerifiedYieldBalance := do
  unless cert.kind = "yield-balance" do
    throw s!"kind: expected \"yield-balance\", got \"{cert.kind}\""
  checkVector "data" #[cert.initialBiomass, cert.yield, cert.substrate, cert.target] 4
  let X0 := cert.initialBiomass.toRat
  let Y := cert.yield.toRat
  let S0 := cert.substrate.toRat
  let Xt := cert.target.toRat
  if hok : YieldBalanceCheck X0 Y S0 Xt then
    pure ⟨X0, Y, S0, Xt, hok⟩
  else
    unless decide (0 ≤ Y) do throw "yield: must not be negative"
    throw s!"biomass: at most {showShort (YieldBalance.biomassQ X0 Y S0 0)} g/L, less than the \
      {showShort Xt} aimed at. {showShort ((Xt - X0) / Y)} g/L of substrate are needed"

/-- `verifyYieldBalance` of a certificate's JSON value. -/
def verifyYieldBalanceOfJson (j : Json) : Except String VerifiedYieldBalance := do
  let cert ← fromJson? (α := YieldBalanceLit) j
  verifyYieldBalance cert

/-- Parse a JSON string and `verifyYieldBalance` it. -/
def verifyYieldBalanceJson (s : String) : Except String VerifiedYieldBalance := do
  let j ← Json.parse s
  verifyYieldBalanceOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.IndustrialBiotechYieldBalance

open Englib.Run Englib.Cert

/-- Checks `yield-balance` certificates. -/
def checkYieldBalance : KindCheck := .json fun j => do
  let V ← verifyYieldBalanceOfJson j
  pure ("reaches",
    s!"  (at most {showShort (YieldBalance.biomassQ V.X0 V.Y V.S0 0)} g/L; ",
    ["a constant yield: maintenance and products lower it",
      "another nutrient or oxygen may limit growth first"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "yield-balance", check := checkYieldBalance }]

end Englib.Cert.Kinds.IndustrialBiotechYieldBalance
