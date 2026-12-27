/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Chemical.Sludge.Defs

/-!
# Activated sludge certificates (JSON)

A `sludge-age` certificate claims that an activated sludge tank keeps its sludge at least a number
of days and its food-to-microorganism ratio at most a value (`Englib.Chemical.Sludge`): the sludge
age is `V X / (Qw Xw)` and the ratio `Q S₀ / (V X)`.

```json
{ "kind": "sludge-age", "volume": {...}, "solids": {...}, "wasteFlow": {...}, "wasteSolids":
  {...}, "flow": {...}, "pollution": {...}, "minAge": {...}, "maxRatio": {...} }
```

Units: m³, kg/m³, m³/day, days, 1/day.

## Main definitions

* `Cert.SludgeAgeLit`, `Cert.VerifiedSludgeAge`, `Cert.verifySludgeAgeJson`.

## Main statements

* `Cert.VerifiedSludgeAge.within`: **the sludge age and the ratio are within the claims**.

## Tags

certificate, JSON, activated sludge, sludge age, F/M ratio
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure SludgeAgeLit where
  /-- Must be `"sludge-age"`. -/
  kind : String
  /-- Tank volume (m³). -/
  volume : RatLit
  /-- Sludge in the tank (kg/m³). -/
  solids : RatLit
  /-- Waste flow (m³/day). -/
  wasteFlow : RatLit
  /-- Sludge in the waste (kg/m³). -/
  wasteSolids : RatLit
  /-- Inflow (m³/day). -/
  flow : RatLit
  /-- Pollution in the inflow (kg/m³). -/
  pollution : RatLit
  /-- Smallest sludge age claimed (days). -/
  minAge : RatLit
  /-- Largest food-to-microorganism ratio claimed (1/day). -/
  maxRatio : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: positive tank and waste, the age at least and the ratio at most the claims. -/
def SludgeAgeCheck (Vt X Qw Xw Q S0 age fm : Rat) : Prop :=
  0 < Vt * X ∧ 0 < Qw * Xw ∧ age ≤ Sludge.sludgeAgeQ Vt X Qw Xw ∧ Sludge.foodToMassQ Q S0 Vt X ≤ fm

instance (Vt X Qw Xw Q S0 age fm : Rat) : Decidable (SludgeAgeCheck Vt X Qw Xw Q S0 age fm) := by
  unfold SludgeAgeCheck; infer_instance

/-- A verified `sludge-age` certificate. -/
structure VerifiedSludgeAge where
  /-- Tank volume (m³). -/
  Vt : Rat
  /-- Sludge in the tank (kg/m³). -/
  X : Rat
  /-- Waste flow (m³/day). -/
  Qw : Rat
  /-- Sludge in the waste (kg/m³). -/
  Xw : Rat
  /-- Inflow (m³/day). -/
  Q : Rat
  /-- Pollution in the inflow (kg/m³). -/
  S0 : Rat
  /-- Smallest sludge age claimed (days). -/
  age : Rat
  /-- Largest food-to-microorganism ratio claimed (1/day). -/
  fm : Rat
  /-- **Proof** of the check. -/
  ok : SludgeAgeCheck Vt X Qw Xw Q S0 age fm
  /-- **Proof** that the inputs are possible: no amount is negative, every share is in `[0, 1]`. -/
  possible : Possible [("flow", Q), ("pollution", S0)]

/-- **The sludge age and the ratio are within the claims.** -/
theorem VerifiedSludgeAge.within (V : VerifiedSludgeAge) :
    V.age ≤ Sludge.sludgeAgeQ V.Vt V.X V.Qw V.Xw ∧ Sludge.foodToMassQ V.Q V.S0 V.Vt V.X ≤ V.fm :=
  ⟨V.ok.2.2.1, V.ok.2.2.2⟩

/-- Validate a raw `sludge-age` certificate. -/
def verifySludgeAge (cert : SludgeAgeLit) : Except String VerifiedSludgeAge := do
  unless cert.kind = "sludge-age" do
    throw s!"kind: expected \"sludge-age\", got \"{cert.kind}\""
  checkVector "data" #[cert.volume, cert.solids, cert.wasteFlow, cert.wasteSolids, cert.flow,
    cert.pollution, cert.minAge, cert.maxRatio] 8
  let Vt := cert.volume.toRat
  let X := cert.solids.toRat
  let Qw := cert.wasteFlow.toRat
  let Xw := cert.wasteSolids.toRat
  let Q := cert.flow.toRat
  let S0 := cert.pollution.toRat
  let age := cert.minAge.toRat
  let fm := cert.maxRatio.toRat
  let hs ← possible? [("flow", Q), ("pollution", S0)]
  if hok : SludgeAgeCheck Vt X Qw Xw Q S0 age fm then
    pure ⟨Vt, X, Qw, Xw, Q, S0, age, fm, hok, hs.down⟩
  else
    unless decide (0 < Vt * X ∧ 0 < Qw * Xw) do
      throw "volume, solids, wasteFlow, wasteSolids: must be positive"
    unless decide (age ≤ Sludge.sludgeAgeQ Vt X Qw Xw) do
      throw s!"sludge age: {showShort (Sludge.sludgeAgeQ Vt X Qw Xw)} days, less than the \
        {showShort age} claimed. A waste flow of \
        {showShort (Sludge.wasteFlowQ Vt X age Xw)} gives it"
    throw s!"ratio: {showShort (Sludge.foodToMassQ Q S0 Vt X)} per day, above the {showShort fm} \
      claimed"

/-- `verifySludgeAge` of a certificate's JSON value. -/
def verifySludgeAgeOfJson (j : Json) : Except String VerifiedSludgeAge := do
  let cert ← fromJson? (α := SludgeAgeLit) j
  verifySludgeAge cert

/-- Parse a JSON string and `verifySludgeAge` it. -/
def verifySludgeAgeJson (s : String) : Except String VerifiedSludgeAge := do
  let j ← Json.parse s
  verifySludgeAgeOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.ChemicalSludgeAge

open Englib.Run Englib.Cert

/-- Checks `sludge-age` certificates. -/
def checkSludgeAge : KindCheck := .json fun j => do
  let V ← verifySludgeAgeOfJson j
  pure ("sludge-ok",
    s!"  (age {showShort (Sludge.sludgeAgeQ V.Vt V.X V.Qw V.Xw)} days; ",
    ["steady operation; sludge lost with the clarified water is neglected",
      "the ages and ratios asked come from the design method used"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "sludge-age", check := checkSludgeAge }]

end Englib.Cert.Kinds.ChemicalSludgeAge
