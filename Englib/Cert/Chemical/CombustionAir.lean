/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Chemical.Combustion.Defs

/-!
# Combustion air certificates (JSON)

A `combustion-air` certificate claims that a burner supplies at least a given ratio of the oxygen
needed to burn a fuel `CₓHᵧO_z` completely, at least 1 (`Englib.Chemical.Combustion`): one mole of
fuel needs `x + y/4 − z/2` moles of O₂, and with at least that much supplied oxygen is left in the
flue gas.

```json
{ "kind": "combustion-air", "carbon": {...}, "hydrogen": {...}, "oxygenAtoms": {...}, "supplied":
  {...}, "minRatio": {...} }
```

Units: moles per mole of fuel; the ratios have none.

## Main definitions

* `Cert.CombustionAirLit`, `Cert.VerifiedCombustionAir`, `Cert.verifyCombustionAirJson`.

## Main statements

* `Cert.VerifiedCombustionAir.ratio_ge` (in `Englib.Cert.Chemical.CombustionAir.Meaning`): **the air
  ratio is at least the claim and oxygen is left
  over**.

## Tags

certificate, JSON, combustion, excess air, stoichiometry
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure CombustionAirLit where
  /-- Must be `"combustion-air"`. -/
  kind : String
  /-- Carbon atoms per molecule `x`. -/
  carbon : RatLit
  /-- Hydrogen atoms `y`. -/
  hydrogen : RatLit
  /-- Oxygen atoms `z`. -/
  oxygenAtoms : RatLit
  /-- Moles of O₂ supplied per mole of fuel. -/
  supplied : RatLit
  /-- Smallest ratio of supplied to needed oxygen claimed, at least 1. -/
  minRatio : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: some oxygen needed, a ratio at least 1, and `n × needed ≤ supplied`. -/
def CombustionAirCheck (x y z s n : Rat) : Prop :=
  0 < Combustion.oxygenQ x y z ∧ 1 ≤ n ∧ n * Combustion.oxygenQ x y z ≤ s

instance (x y z s n : Rat) : Decidable (CombustionAirCheck x y z s n) := by
  unfold CombustionAirCheck; infer_instance

/-- A verified `combustion-air` certificate. -/
structure VerifiedCombustionAir where
  /-- Carbon atoms per molecule `x`. -/
  x : Rat
  /-- Hydrogen atoms `y`. -/
  y : Rat
  /-- Oxygen atoms `z`. -/
  z : Rat
  /-- Moles of O₂ supplied per mole of fuel. -/
  s : Rat
  /-- Smallest ratio of supplied to needed oxygen claimed, at least 1. -/
  n : Rat
  /-- **Proof** of the check. -/
  ok : CombustionAirCheck x y z s n
  /-- **Proof** that the inputs are possible: no amount is negative, every share is in `[0, 1]`. -/
  possible : Possible [("carbon", x), ("hydrogen", y), ("oxygenAtoms", z), ("supplied", s)]

/-- Validate a raw `combustion-air` certificate. -/
def verifyCombustionAir (c : CombustionAirLit) : Except String VerifiedCombustionAir := do
  unless c.kind = "combustion-air" do
    throw s!"kind: expected \"combustion-air\", got \"{c.kind}\""
  checkVector "data" #[c.carbon, c.hydrogen, c.oxygenAtoms, c.supplied, c.minRatio] 5
  let x := c.carbon.toRat
  let y := c.hydrogen.toRat
  let z := c.oxygenAtoms.toRat
  let s := c.supplied.toRat
  let n := c.minRatio.toRat
  let hs ← possible? [("carbon", x), ("hydrogen", y), ("oxygenAtoms", z), ("supplied", s)]
  if h : CombustionAirCheck x y z s n then
    pure ⟨x, y, z, s, n, h, hs.down⟩
  else
    unless decide (0 < Combustion.oxygenQ x y z) do throw "fuel: it needs no oxygen"
    unless decide (1 ≤ n) do throw "minRatio: must be at least 1 for complete burning"
    let need := Combustion.oxygenQ x y z
    throw s!"air: {showShort (s / need)} times the oxygen needed, less than the {showShort n} \
      claimed. {showShort (n * need)} mol O₂ per mol of fuel is needed"

/-- `verifyCombustionAir` of a certificate's JSON value. -/
def verifyCombustionAirOfJson (j : Json) : Except String VerifiedCombustionAir := do
  let c ← fromJson? (α := CombustionAirLit) j
  verifyCombustionAir c

/-- Parse a JSON string and `verifyCombustionAir` it. -/
def verifyCombustionAirJson (s : String) : Except String VerifiedCombustionAir := do
  let j ← Json.parse s
  verifyCombustionAirOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.ChemicalCombustionAir

open Englib.Run Englib.Cert

/-- Checks `combustion-air` certificates. -/
def checkCombustionAir : KindCheck := .json fun j => do
  let V ← verifyCombustionAirOfJson j
  pure ("air-ok",
    s!"  (air ratio {showShort (V.s / Combustion.oxygenQ V.x V.y V.z)}; ",
    ["complete burning to CO2 and H2O; mixing is another check",
      "carbon monoxide, soot and NOx are not modelled"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "combustion-air", check := checkCombustionAir }]

end Englib.Cert.Kinds.ChemicalCombustionAir
