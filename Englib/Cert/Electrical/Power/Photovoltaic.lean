/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Electrical.Power.Photovoltaic.Defs

/-!
# Solar string certificates (JSON)

A `pv-string` certificate claims that a string of solar modules stays below the voltage limit of
the inverter on the coldest day expected.

```json
{ "kind": "pv-string", "inverterMax": {}, "voc": {}, "beta": {}, "tref": {}, "tmin": {},
  "modules": 20 }
```

Units: V, V, 1/K, °C, °C. `voc` is the open-circuit voltage of one module at `tref` (datasheet),
`beta` its temperature coefficient (negative for silicon), `tmin` the coldest cell temperature.

## Main definitions

* `Cert.PVStringLit`, `Cert.VerifiedPVString`, `Cert.verifyPVStringJson`.

## Main statements

* `Cert.VerifiedPVString.safe` (in `Englib.Cert.Electrical.Power.Photovoltaic.Meaning`): **at any
  temperature from `tmin` up, the string voltage stays below
  the limit**.

## Tags

certificate, JSON, photovoltaic, string sizing
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure PVStringLit where
  /-- Must be `"pv-string"`. -/
  kind : String
  /-- Highest input voltage of the inverter (V). -/
  inverterMax : RatLit
  /-- Open-circuit voltage of one module at `tref` (V). -/
  voc : RatLit
  /-- Temperature coefficient of that voltage (1/K). -/
  beta : RatLit
  /-- Temperature of the datasheet (°C). -/
  tref : RatLit
  /-- Coldest cell temperature expected (°C). -/
  tmin : RatLit
  /-- Modules in series. -/
  modules : Nat
  deriving FromJson, ToJson, Repr

/-- A verified solar string certificate. -/
structure VerifiedPVString where
  /-- Limit of the inverter. -/
  vmax : Rat
  /-- Voltage of one module at the reference temperature. -/
  voc : Rat
  /-- Temperature coefficient. -/
  β : Rat
  /-- Reference temperature. -/
  tref : Rat
  /-- Coldest temperature. -/
  tmin : Rat
  /-- Modules in series. -/
  n : Nat
  /-- **Proof** of the check. -/
  ok : 0 ≤ voc ∧ β ≤ 0 ∧ (n : Rat) * Photovoltaic.voc voc β tref tmin ≤ vmax

/-- Validate a raw `pv-string` certificate. -/
def verifyPVString (c : PVStringLit) : Except String VerifiedPVString := do
  unless c.kind = "pv-string" do throw s!"kind: expected \"pv-string\", got \"{c.kind}\""
  checkVector "data" #[c.inverterMax, c.voc, c.beta, c.tref, c.tmin] 5
  let vmax := c.inverterMax.toRat
  let voc := c.voc.toRat
  let β := c.beta.toRat
  let tref := c.tref.toRat
  let tmin := c.tmin.toRat
  let n := c.modules
  if h : 0 ≤ voc ∧ β ≤ 0 ∧ (n : Rat) * Photovoltaic.voc voc β tref tmin ≤ vmax then
    pure ⟨vmax, voc, β, tref, tmin, n, h⟩
  else
    unless decide (0 ≤ voc ∧ β ≤ 0) do
      throw "voc, beta: the voltage must not be negative and the coefficient not positive"
    let cold := Photovoltaic.voc voc β tref tmin
    let v := (n : Rat) * cold
    throw s!"at {showDec tmin 1} °C the string reaches {showDec v 1} V, \
      above the limit of {showDec vmax 1} V; at most {Photovoltaic.maxSeriesQ vmax cold} modules \
      fit"

/-- `verifyPVString` of a certificate's JSON value. -/
def verifyPVStringOfJson (j : Json) : Except String VerifiedPVString := do
  let c ← fromJson? (α := PVStringLit) j
  verifyPVString c

/-- Parse a JSON string and `verifyPVString` it. -/
def verifyPVStringJson (s : String) : Except String VerifiedPVString := do
  let j ← Json.parse s
  verifyPVStringOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.ElectricalPowerPhotovoltaic

open Englib.Run Englib.Cert

/-- Checks `pv-string` certificates. -/
def checkPvString : KindCheck := .json fun j => do
  let V ← verifyPVStringOfJson j
  pure ("within-limit",
    s!"  ({V.n} modules, limit {V.vmax} V; ",
    ["datasheet values", "coldest cell temperature on site"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "pv-string", check := checkPvString }]

end Englib.Cert.Kinds.ElectricalPowerPhotovoltaic
