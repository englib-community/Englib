/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Finance.CarbonPrice

/-!
# Carbon abatement certificates (JSON)

A `carbon-abatement` certificate claims that a project that avoids `t` tonnes of CO₂ for a cost `C`
pays for itself at a carbon price `p`, and at any higher price (`Englib.Finance.CarbonPrice`): it
pays exactly when its cost per tonne `C / t` is at most the price.

```json
{ "kind": "carbon-abatement", "cost": {...}, "tonnes": {...}, "price": {...} }
```

Units: one currency for the cost and the price per tonne; tonnes of CO₂.

## Main definitions

* `Cert.CarbonAbatementLit`, `Cert.VerifiedCarbonAbatement`, `Cert.verifyCarbonAbatementJson`.

## Main statements

* `Cert.VerifiedCarbonAbatement.pays`: **the project pays**, at this carbon price and any higher
  one.

## Tags

certificate, JSON, carbon price, abatement cost
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure CarbonAbatementLit where
  /-- Must be `"carbon-abatement"`. -/
  kind : String
  /-- Cost of the project. -/
  cost : RatLit
  /-- Tonnes of CO₂ avoided. -/
  tonnes : RatLit
  /-- Carbon price per tonne. -/
  price : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: some CO₂ avoided and `C / t ≤ p`. -/
def CarbonAbatementCheck (C t p : ℚ) : Prop :=
  0 < t ∧ CarbonPrice.abatementCost C t ≤ p

instance (C t p : ℚ) : Decidable (CarbonAbatementCheck C t p) := by
  unfold CarbonAbatementCheck; infer_instance

/-- A verified `carbon-abatement` certificate. -/
structure VerifiedCarbonAbatement where
  /-- Cost of the project. -/
  C : ℚ
  /-- Tonnes of CO₂ avoided. -/
  t : ℚ
  /-- Carbon price per tonne. -/
  p : ℚ
  /-- **Proof** of the check. -/
  ok : CarbonAbatementCheck C t p

/-- **The project pays**: its net value is not negative at this price and any higher one. -/
theorem VerifiedCarbonAbatement.pays (V : VerifiedCarbonAbatement) {q : ℚ} (h : V.p ≤ q) :
    0 ≤ CarbonPrice.net q V.t V.C :=
  (CarbonPrice.net_nonneg_iff V.ok.1).2 (V.ok.2.trans h)

/-- Validate a raw `carbon-abatement` certificate. -/
def verifyCarbonAbatement (c : CarbonAbatementLit) : Except String VerifiedCarbonAbatement := do
  unless c.kind = "carbon-abatement" do
    throw s!"kind: expected \"carbon-abatement\", got \"{c.kind}\""
  checkVector "data" #[c.cost, c.tonnes, c.price] 3
  let C := c.cost.toRat
  let t := c.tonnes.toRat
  let p := c.price.toRat
  if h : CarbonAbatementCheck C t p then
    pure ⟨C, t, p, h⟩
  else
    unless decide (0 < t) do throw "tonnes: must be positive"
    throw s!"abatement: {showShort (CarbonPrice.abatementCost C t)} per tonne, above the price of \
      {showShort p}"

/-- Parse a JSON string and `verifyCarbonAbatement` it. -/
def verifyCarbonAbatementJson (s : String) : Except String VerifiedCarbonAbatement := do
  let j ← Json.parse s
  let c ← fromJson? (α := CarbonAbatementLit) j
  verifyCarbonAbatement c

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.FinanceCarbonAbatement

open Englib.Run Englib.Cert

/-- Checks `carbon-abatement` certificates. -/
def checkCarbonAbatement : KindCheck := .simple fun contents => do
  let V ← verifyCarbonAbatementJson contents
  pure ("pays",
    s!"  ({showShort (CarbonPrice.abatementCost V.C V.t)} per tonne; ",
    ["cost and tonnes over the same life, both discounted the same way",
      "tonnes avoided against a stated baseline"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "carbon-abatement", check := checkCarbonAbatement }]

end Englib.Cert.Kinds.FinanceCarbonAbatement
