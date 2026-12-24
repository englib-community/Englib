/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Maritime.FreshWater.Defs

/-!
# Draught certificates (JSON)

A `draught` certificate claims that a ship loaded to a draught in sea water stays within its
largest draught when it sails into less dense water (a river port, a lake).

```json
{ "kind": "draught", "draught": {}, "density": {}, "lowestDensity": {}, "maxDraught": {} }
```

Units: m, kg/m³, kg/m³, m. The hull is taken as wall-sided near the waterline. The largest draught
comes from the load line rules or the port; this check is not a load line survey.

## Main definitions

* `Cert.DraughtLit`, `Cert.VerifiedDraught`, `Cert.verifyDraughtJson`.

## Main statements

* `Cert.VerifiedDraught.within` (in `Englib.Cert.Maritime.FreshWater.Meaning`): **in any water at
  least as dense as `lowestDensity`, the draught
  is at most the largest one**.

## Tags

certificate, JSON, draught, fresh water allowance, load line
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure DraughtLit where
  /-- Must be `"draught"`. -/
  kind : String
  /-- Draught measured (m). -/
  draught : RatLit
  /-- Density of the water where it was measured (kg/m³). -/
  density : RatLit
  /-- Lowest density of water on the route (kg/m³). -/
  lowestDensity : RatLit
  /-- Largest draught allowed (m). -/
  maxDraught : RatLit
  deriving FromJson, ToJson, Repr

/-- A verified draught certificate. -/
structure VerifiedDraught where
  /-- Draught measured. -/
  T : Rat
  /-- Density there. -/
  ρ : Rat
  /-- Lowest density. -/
  ρmin : Rat
  /-- Largest draught. -/
  Tmax : Rat
  /-- **Proof** of the check. -/
  ok : 0 < ρmin ∧ 0 ≤ T ∧ 0 ≤ ρ ∧ FreshWater.draughtQ T ρ ρmin ≤ Tmax

/-- Validate a raw `draught` certificate. -/
def verifyDraught (c : DraughtLit) : Except String VerifiedDraught := do
  unless c.kind = "draught" do throw s!"kind: expected \"draught\", got \"{c.kind}\""
  checkVector "data" #[c.draught, c.density, c.lowestDensity, c.maxDraught] 4
  let T := c.draught.toRat
  let ρ := c.density.toRat
  let ρmin := c.lowestDensity.toRat
  let Tmax := c.maxDraught.toRat
  if h : 0 < ρmin ∧ 0 ≤ T ∧ 0 ≤ ρ ∧ FreshWater.draughtQ T ρ ρmin ≤ Tmax then
    pure ⟨T, ρ, ρmin, Tmax, h⟩
  else
    unless decide (0 < ρmin ∧ 0 ≤ T ∧ 0 ≤ ρ) do
      throw "draught, densities: must be positive"
    throw s!"in water of {showDec ρmin 0} kg/m³ the ship floats at \
      {showDec (FreshWater.draughtQ T ρ ρmin) 3} m, deeper than {showDec Tmax 3} m"

/-- `verifyDraught` of a certificate's JSON value. -/
def verifyDraughtOfJson (j : Json) : Except String VerifiedDraught := do
  let c ← fromJson? (α := DraughtLit) j
  verifyDraught c

/-- Parse a JSON string and `verifyDraught` it. -/
def verifyDraughtJson (s : String) : Except String VerifiedDraught := do
  let j ← Json.parse s
  verifyDraughtOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.MaritimeFreshWater

open Englib.Run Englib.Cert

/-- Checks `draught` certificates. -/
def checkDraught : KindCheck := .json fun j => do
  let V ← verifyDraughtOfJson j
  pure ("within-draught",
    s!"  ({V.T} m measured; ",
    ["draught read at the marks", "density of the water"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "draught", check := checkDraught }]

end Englib.Cert.Kinds.MaritimeFreshWater
