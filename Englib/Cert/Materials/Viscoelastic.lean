/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Core.Elementary.Exp.Defs

/-!
# Creep certificates (JSON)

A `creep-strain` certificate claims that a plastic part under a constant stress creeps at most
to a given strain by a given time, with the Kelvin–Voigt model (`Englib.Materials.Viscoelastic`):
`ε(t) = σ / E (1 − e^(−t/τ))`:

```json
{ "kind": "creep-strain", "stress": {...}, "modulus": {...}, "timeConstant": {...},
  "time": {...}, "maxStrain": {...} }
```

Units: any one stress unit for the stress and the modulus, any one time unit for the time
constant and the time; the strain has no unit.

## Main definitions

* `Cert.CreepLit`, `Cert.VerifiedCreep`, `Cert.verifyCreepJson`.

## Main statements

* `Cert.VerifiedCreep.creep_le`: **the strain stays at most the one claimed** until the time
  given.

## Tags

certificate, JSON, creep, viscoelastic, Kelvin–Voigt, plastics
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure CreepLit where
  /-- Must be `"creep-strain"`. -/
  kind : String
  /-- Constant stress. -/
  stress : RatLit
  /-- Modulus `E` of the spring (same unit). -/
  modulus : RatLit
  /-- Time constant `τ` (time). -/
  timeConstant : RatLit
  /-- Time until which the claim holds (same unit). -/
  time : RatLit
  /-- Largest strain claimed. -/
  maxStrain : RatLit
  deriving FromJson, ToJson, Repr

/-- An upper bound of the creep strain at time `t`. -/
def creepHi (σ E τ t : Rat) : Rat := σ / E * (1 - ExpBounds.expLoQ (-(t / τ)))

/-- A verified `creep-strain` certificate. -/
structure VerifiedCreep where
  /-- Stress. -/
  σ : Rat
  /-- Modulus. -/
  E : Rat
  /-- Time constant. -/
  τ : Rat
  /-- Time. -/
  t : Rat
  /-- Strain claimed. -/
  εmax : Rat
  /-- **Checked**: data. -/
  hdata : 0 ≤ σ ∧ 0 < E ∧ 0 < τ
  /-- **Checked**: the upper bound of the strain is at most the claim. -/
  ok : creepHi σ E τ t ≤ εmax

/-- Validate a raw `creep-strain` certificate. -/
def verifyCreep (c : CreepLit) : Except String VerifiedCreep := do
  unless c.kind = "creep-strain" do
    throw s!"kind: expected \"creep-strain\", got \"{c.kind}\""
  checkVector "data" #[c.stress, c.modulus, c.timeConstant, c.time, c.maxStrain] 5
  let σ := c.stress.toRat
  let E := c.modulus.toRat
  let τ := c.timeConstant.toRat
  let t := c.time.toRat
  let εmax := c.maxStrain.toRat
  if h : (0 ≤ σ ∧ 0 < E ∧ 0 < τ) ∧ creepHi σ E τ t ≤ εmax then
    pure ⟨σ, E, τ, t, εmax, h.1, h.2⟩
  else
    unless decide (0 ≤ σ) do throw "stress: must not be negative"
    unless decide (0 < E ∧ 0 < τ) do throw "modulus, timeConstant: must be positive"
    let hi := creepHi σ E τ t
    throw s!"strain: the part may creep to {showShort hi} by the time {showShort t}, more \
      than the {showShort εmax} claimed{beyondText hi εmax} (it tends to σ/E = \
      {showShort (σ / E)})"

/-- `verifyCreep` of a certificate's JSON value. -/
def verifyCreepOfJson (j : Json) : Except String VerifiedCreep := do
  let c ← fromJson? (α := CreepLit) j
  verifyCreep c

/-- Parse a JSON string and `verifyCreep` it. -/
def verifyCreepJson (s : String) : Except String VerifiedCreep := do
  let j ← Json.parse s
  verifyCreepOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.MaterialsViscoelastic

open Englib.Run Englib.Cert

/-- Checks `creep-strain` certificates. -/
def checkCreep : KindCheck := .json fun j => do
  let C ← verifyCreepOfJson j
  pure ("creep-ok",
    s!"  (strain at most {showShort (creepHi C.σ C.E C.τ C.t)} until {showShort C.t}, " ++
      s!"{showShort C.εmax} claimed; ",
    ["Kelvin–Voigt model (one spring, one damper), constant stress and temperature",
      "E and τ fitted to creep tests of the material at the service temperature"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "creep-strain", check := checkCreep }]

end Englib.Cert.Kinds.MaterialsViscoelastic
