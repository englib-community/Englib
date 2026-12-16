/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.IndustrialBiotech.EnzymeKinetics

/-!
# Enzyme rate certificates (JSON)

An `enzyme-rate` certificate claims that an enzyme reaction runs at least at a given rate at a
substrate concentration, and at every higher one (`Englib.IndustrialBiotech.EnzymeKinetics`,
Michaelis–Menten): the rate is `V_max S / (K_m + S)`.

```json
{ "kind": "enzyme-rate", "vmax": {...}, "km": {...}, "substrate": {...}, "minRate": {...} }
```

Units: one rate unit for `V_max` and the claim (mmol/L/min, for instance); one concentration
unit for `K_m` and `S`.

## Main definitions

* `Cert.EnzymeLit`, `Cert.VerifiedEnzyme`, `Cert.verifyEnzymeJson`.

## Main statements

* `Cert.VerifiedEnzyme.rate_ge`: **the reaction runs at least at the rate claimed**, at this
  substrate concentration and every higher one.

## Tags

certificate, JSON, Michaelis-Menten, enzyme kinetics
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure EnzymeLit where
  /-- Must be `"enzyme-rate"`. -/
  kind : String
  /-- Maximum rate. -/
  vmax : RatLit
  /-- Michaelis constant. -/
  km : RatLit
  /-- Substrate concentration. -/
  substrate : RatLit
  /-- Smallest rate claimed. -/
  minRate : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: physical data and the rate at least the claim. -/
def EnzymeCheck (Vm Km S v : ℚ) : Prop :=
  0 ≤ Vm ∧ 0 < Km ∧ 0 ≤ S ∧ v ≤ Enzyme.rate ⟨Vm, Km⟩ S

instance (Vm Km S v : ℚ) : Decidable (EnzymeCheck Vm Km S v) := by
  unfold EnzymeCheck; infer_instance

/-- A verified `enzyme-rate` certificate. -/
structure VerifiedEnzyme where
  /-- Maximum rate. -/
  Vm : ℚ
  /-- Michaelis constant. -/
  Km : ℚ
  /-- Substrate concentration. -/
  S : ℚ
  /-- Smallest rate claimed. -/
  v : ℚ
  /-- **Proof** of the check. -/
  ok : EnzymeCheck Vm Km S v

/-- **The reaction runs at least at the rate claimed**, at this substrate concentration and every
higher one. -/
theorem VerifiedEnzyme.rate_ge (V : VerifiedEnzyme) {T : ℚ} (h : V.S ≤ T) :
    V.v ≤ Enzyme.rate ⟨V.Vm, V.Km⟩ T :=
  V.ok.2.2.2.trans (saturation_le_saturation V.ok.1 V.ok.2.1 V.ok.2.2.1 h)

/-- Validate a raw `enzyme-rate` certificate. -/
def verifyEnzyme (c : EnzymeLit) : Except String VerifiedEnzyme := do
  unless c.kind = "enzyme-rate" do
    throw s!"kind: expected \"enzyme-rate\", got \"{c.kind}\""
  checkVector "data" #[c.vmax, c.km, c.substrate, c.minRate] 4
  let Vm := c.vmax.toRat
  let Km := c.km.toRat
  let S := c.substrate.toRat
  let v := c.minRate.toRat
  if h : EnzymeCheck Vm Km S v then
    pure ⟨Vm, Km, S, v, h⟩
  else
    unless decide (0 ≤ Vm ∧ 0 ≤ S) do throw "vmax, substrate: must not be negative"
    unless decide (0 < Km) do throw "km: must be positive"
    let got := Enzyme.rate ⟨Vm, Km⟩ S
    let need := if v < Vm then
      s!" A substrate concentration of {showShort (Km * v / (Vm - v))} reaches it" else
      " No substrate concentration reaches it: the rate stays below vmax"
    throw s!"rate: {showShort got}, less than the {showShort v} claimed{beyondText got v}.{need}"

/-- Parse a JSON string and `verifyEnzyme` it. -/
def verifyEnzymeJson (s : String) : Except String VerifiedEnzyme := do
  let j ← Json.parse s
  let c ← fromJson? (α := EnzymeLit) j
  verifyEnzyme c

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.IndustrialBiotechEnzyme

open Englib.Run Englib.Cert

/-- Checks `enzyme-rate` certificates. -/
def checkEnzyme : KindCheck := .simple fun contents => do
  let V ← verifyEnzymeJson contents
  pure ("rate-ok",
    s!"  ({showShort (Enzyme.rate ⟨V.Vm, V.Km⟩ V.S)}; ",
    ["Michaelis-Menten kinetics: no inhibition, no substrate depletion",
      "vmax and km measured at the pH and temperature of use"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "enzyme-rate", check := checkEnzyme }]

end Englib.Cert.Kinds.IndustrialBiotechEnzyme
