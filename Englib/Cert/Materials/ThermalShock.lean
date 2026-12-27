/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Materials.ThermalShock.Defs

/-!
# Thermal shock certificates (JSON)

A `thermal-shock` certificate claims that a plate held at its edges survives a sudden change of
temperature: the thermal stress stays below the strength.

```json
{ "kind": "thermal-shock", "modulus": {}, "expansion": {}, "poisson": {}, "jump": {},
  "strength": {} }
```

Units: Pa, 1/K, no unit (Poisson ratio), K, Pa. Brittle material, plate fully restrained, the
strength from tests.

## Main definitions

* `Cert.ThermalShockLit`, `Cert.VerifiedThermalShock`, `Cert.verifyThermalShockJson`.

## Main statements

* `Cert.VerifiedThermalShock.within` (in `Englib.Cert.Materials.ThermalShock.Meaning`): **the jump
  is at most the largest jump allowed**.

## Tags

certificate, JSON, thermal shock, ceramics
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure ThermalShockLit where
  /-- Must be `"thermal-shock"`. -/
  kind : String
  /-- Young modulus (Pa). -/
  modulus : RatLit
  /-- Thermal expansion (1/K). -/
  expansion : RatLit
  /-- Poisson ratio. -/
  poisson : RatLit
  /-- Temperature jump (K). -/
  jump : RatLit
  /-- Strength (Pa). -/
  strength : RatLit
  deriving FromJson, ToJson, Repr

/-- A verified `thermal-shock` certificate. -/
structure VerifiedThermalShock where
  /-- Young modulus (Pa). -/
  E : Rat
  /-- Thermal expansion (1/K). -/
  α : Rat
  /-- Poisson ratio. -/
  ν : Rat
  /-- Temperature jump (K). -/
  ΔT : Rat
  /-- Strength (Pa). -/
  σf : Rat
  /-- **Proof** of the check. -/
  ok : 0 < E * α ∧ ν < 1 ∧ ThermalShock.stressQ E α ν ΔT ≤ σf
  /-- **Proof** for the opposite jump: a negative jump (heating instead of cooling) is no way
  around the check. -/
  reversed : ThermalShock.stressQ E α ν (-ΔT) ≤ σf

/-- The thermal stress as a function of the temperature jump, modulus, expansion and Poisson's
ratio, and those inputs by name, for advice (`adviseOk`, `adviseFail`). -/
def thermalShockModel (E α ν ΔT : Rat) : (Array Rat → Rat) × Array (String × Rat) :=
  (fun xs => ThermalShock.stressQ (xs.getD 1 0) (xs.getD 2 0) (xs.getD 3 0) (xs.getD 0 0),
    #[("temperature jump", ΔT), ("modulus", E), ("expansion", α), ("Poisson's ratio", ν)])

/-- Validate a raw `thermal-shock` certificate. -/
def verifyThermalShock (c : ThermalShockLit) : Except String VerifiedThermalShock := do
  unless c.kind = "thermal-shock" do throw s!"kind: expected \"thermal-shock\", got \"{c.kind}\""
  checkVector "data" #[c.modulus, c.expansion, c.poisson, c.jump, c.strength] 5
  let E := c.modulus.toRat
  let α := c.expansion.toRat
  let ν := c.poisson.toRat
  let ΔT := c.jump.toRat
  let σf := c.strength.toRat
  if h : (0 < E * α ∧ ν < 1 ∧ ThermalShock.stressQ E α ν ΔT ≤ σf) ∧
      ThermalShock.stressQ E α ν (-ΔT) ≤ σf then
    pure ⟨E, α, ν, ΔT, σf, h.1, h.2⟩
  else
    unless decide (0 < E * α ∧ ν < 1) do
      throw "modulus and expansion must be positive, poisson below 1"
    let (f, xs) := thermalShockModel E α ν ΔT.abs
    throw s!"the jump is {showDec ΔT 1} K, but the material survives at most \
      {showDec (ThermalShock.maxJumpQ σf ν E α) 1} K.{adviseFail f xs σf true}"

/-- `verifyThermalShock` of a certificate's JSON value. -/
def verifyThermalShockOfJson (j : Json) : Except String VerifiedThermalShock := do
  let c ← fromJson? (α := ThermalShockLit) j
  verifyThermalShock c

/-- Parse a JSON string and `verifyThermalShock` it. -/
def verifyThermalShockJson (s : String) : Except String VerifiedThermalShock := do
  let j ← Json.parse s
  verifyThermalShockOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.MaterialsThermalShock

open Englib.Run Englib.Cert

/-- Checks `thermal-shock` certificates. -/
def checkThermalShock : KindCheck := .json fun j => do
  let V ← verifyThermalShockOfJson j
  pure ("survives",
    s!"  (jump {showShort V.ΔT} K; {(fun (f, xs) => adviseOk f xs V.σf true
      "thermal stress") (thermalShockModel V.E V.α V.ν V.ΔT)}; ",
    ["strength from tests of the material", "elastic and thermal data of the material"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "thermal-shock", check := checkThermalShock }]

end Englib.Cert.Kinds.MaterialsThermalShock
