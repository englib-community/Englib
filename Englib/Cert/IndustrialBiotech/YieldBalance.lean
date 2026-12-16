/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.IndustrialBiotech.YieldBalance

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

* `Cert.VerifiedYieldBalance.reaches`: **all the substrate gives the target**.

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
def YieldBalanceCheck (X0 Y S0 Xt : ℚ) : Prop :=
  0 ≤ Y ∧ Xt ≤ YieldBalance.biomass X0 Y S0 0

instance (X0 Y S0 Xt : ℚ) : Decidable (YieldBalanceCheck X0 Y S0 Xt) := by
  unfold YieldBalanceCheck; infer_instance

/-- A verified `yield-balance` certificate. -/
structure VerifiedYieldBalance where
  /-- Initial biomass (g/L). -/
  X0 : ℚ
  /-- Yield (g biomass / g substrate). -/
  Y : ℚ
  /-- Substrate fed (g/L). -/
  S0 : ℚ
  /-- Biomass aimed at (g/L). -/
  Xt : ℚ
  /-- **Proof** of the check. -/
  ok : YieldBalanceCheck X0 Y S0 Xt

/-- **All the substrate gives the target**, and no culture with substrate left gives more than all
of it. -/
theorem VerifiedYieldBalance.reaches (V : VerifiedYieldBalance) {S : ℚ} (hS : 0 ≤ S) :
    V.Xt ≤ YieldBalance.biomass V.X0 V.Y V.S0 0 ∧
      YieldBalance.biomass V.X0 V.Y V.S0 S ≤ YieldBalance.biomass V.X0 V.Y V.S0 0 :=
  ⟨V.ok.2, YieldBalance.biomass_le V.ok.1 hS⟩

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
    throw s!"biomass: at most {showShort (YieldBalance.biomass X0 Y S0 0)} g/L, less than the \
      {showShort Xt} aimed at. {showShort ((Xt - X0) / Y)} g/L of substrate are needed"

/-- Parse a JSON string and `verifyYieldBalance` it. -/
def verifyYieldBalanceJson (s : String) : Except String VerifiedYieldBalance := do
  let j ← Json.parse s
  let cert ← fromJson? (α := YieldBalanceLit) j
  verifyYieldBalance cert

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.IndustrialBiotechYieldBalance

open Englib.Run Englib.Cert

/-- Checks `yield-balance` certificates. -/
def checkYieldBalance : KindCheck := .simple fun contents => do
  let V ← verifyYieldBalanceJson contents
  pure ("reaches",
    s!"  (at most {showShort (YieldBalance.biomass V.X0 V.Y V.S0 0)} g/L; ",
    ["a constant yield: maintenance and products lower it",
      "another nutrient or oxygen may limit growth first"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "yield-balance", check := checkYieldBalance }]

end Englib.Cert.Kinds.IndustrialBiotechYieldBalance
