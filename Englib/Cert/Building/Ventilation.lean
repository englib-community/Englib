/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Building.Ventilation.Defs

/-!
# Ventilation flow certificates (JSON)

A `ventilation-flow` certificate claims that a fresh air flow meets both usual requirements of a
room (`Englib.Building.Ventilation`): `n` air changes per hour of its volume `V`, and `q` per
person for `p` people: the flow must be at least `max (n V) (q p)`.

```json
{ "kind": "ventilation-flow", "airChanges": {...}, "volume": {...}, "perPerson": {...}, "people":
  {...}, "flow": {...} }
```

Units: 1/h, m³, m³/h per person, persons, m³/h. The rates `n` and `q` come from the code or
standard that applies, which the certificate carries; Englib does not transcribe them.

## Main definitions

* `Cert.VentilationLit`, `Cert.VerifiedVentilation`, `Cert.verifyVentilationJson`.

## Main statements

* `Cert.VerifiedVentilation.meets` (in `Englib.Cert.Building.Ventilation.Meaning`): **the flow meets
  both parts of the requirement**.

## Tags

certificate, JSON, ventilation, fresh air, air changes
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure VentilationLit where
  /-- Must be `"ventilation-flow"`. -/
  kind : String
  /-- Air changes per hour required. -/
  airChanges : RatLit
  /-- Volume of the room (m³). -/
  volume : RatLit
  /-- Fresh air per person required (m³/h). -/
  perPerson : RatLit
  /-- Number of people. -/
  people : RatLit
  /-- Flow supplied (m³/h). -/
  flow : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: the flow meets the requirement. -/
def VentilationCheck (n V q p Q : Rat) : Prop :=
  Ventilation.requiredQ n V q p ≤ Q

instance (n V q p Q : Rat) : Decidable (VentilationCheck n V q p Q) := by
  unfold VentilationCheck; infer_instance

/-- A verified `ventilation-flow` certificate. -/
structure VerifiedVentilation where
  /-- Air changes per hour required. -/
  n : Rat
  /-- Volume of the room (m³). -/
  V : Rat
  /-- Fresh air per person required (m³/h). -/
  q : Rat
  /-- Number of people. -/
  p : Rat
  /-- Flow supplied (m³/h). -/
  Q : Rat
  /-- **Proof** of the check. -/
  ok : VentilationCheck n V q p Q
  /-- **Proof** that the inputs are possible: no amount is negative, every share is in `[0, 1]`. -/
  possible : Possible [("airChanges", n), ("volume", V), ("perPerson", q), ("people", p)]

/-- Validate a raw `ventilation-flow` certificate. -/
def verifyVentilation (c : VentilationLit) : Except String VerifiedVentilation := do
  unless c.kind = "ventilation-flow" do
    throw s!"kind: expected \"ventilation-flow\", got \"{c.kind}\""
  checkVector "data" #[c.airChanges, c.volume, c.perPerson, c.people, c.flow] 5
  let n := c.airChanges.toRat
  let V := c.volume.toRat
  let q := c.perPerson.toRat
  let p := c.people.toRat
  let Q := c.flow.toRat
  let hs ← possible? [("airChanges", n), ("volume", V), ("perPerson", q), ("people", p)]
  if h : VentilationCheck n V q p Q then
    pure ⟨n, V, q, p, Q, h, hs.down⟩
  else
    let need := Ventilation.requiredQ n V q p
    let which := if q * p ≤ n * V then "air changes" else "people"
    throw s!"flow: {showShort Q} m³/h, less than the {showShort need} m³/h required (set by the \
      {which}){beyondText Q need}"

/-- `verifyVentilation` of a certificate's JSON value. -/
def verifyVentilationOfJson (j : Json) : Except String VerifiedVentilation := do
  let c ← fromJson? (α := VentilationLit) j
  verifyVentilation c

/-- Parse a JSON string and `verifyVentilation` it. -/
def verifyVentilationJson (s : String) : Except String VerifiedVentilation := do
  let j ← Json.parse s
  verifyVentilationOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.BuildingVentilation

open Englib.Run Englib.Cert

/-- Checks `ventilation-flow` certificates. -/
def checkVentilation : KindCheck := .json fun j => do
  let V ← verifyVentilationOfJson j
  pure ("flow-ok",
    s!"  ({showShort V.Q} m³/h, {showShort (Ventilation.requiredQ V.n V.V V.q V.p)} " ++
      s!"m³/h required; ",
    ["the rates from the code or standard that applies (cited by the author)",
      "fresh air fully mixed in the room"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "ventilation-flow", check := checkVentilation }]

end Englib.Cert.Kinds.BuildingVentilation
