/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Resources.Nuclear.SteamGenerator.Defs

/-!
# Steam generator certificates (JSON)

A `steam-generator` certificate claims that a steam generator transfers at least the
heat `needed`. **Outside the tests it is refused.**

```json
{ "kind": "steam-generator", "flow": {}, "conductance": {}, "hot": {},
  "saturation": {}, "needed": {}, "tests": [[{"name": "...", "value": {}}]],
  "conditions": [] }
```

## Main definitions

* `Cert.SteamGeneratorLit`, `Cert.VerifiedSteamGenerator`, `Cert.verifySteamGeneratorJson`.

## Main statements

* `Cert.VerifiedSteamGenerator.le_heat` (in `Englib.Cert.Resources.Nuclear.SteamGenerator.Meaning`):
  the heat of the model is at least `needed`.

## Implementation notes

`flow`, `conductance`, `hot` and `saturation` are always in the range check, with the
values of the calculation: every test must be recorded with them.

## Tags

certificate, steam generator, range of validity, JSON
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

open Nuclear

/-- Raw (untrusted) steam generator certificate. -/
structure SteamGeneratorLit where
  /-- Must be `"steam-generator"`. -/
  kind : String
  /-- Heat capacity flow of the hot water. -/
  flow : RatLit
  /-- Conductance. -/
  conductance : RatLit
  /-- Inlet temperature. -/
  hot : RatLit
  /-- Boiling temperature. -/
  saturation : RatLit
  /-- Heat needed. -/
  needed : RatLit
  /-- Parameters of each test. -/
  tests : Array (Array ParameterLit)
  /-- Other conditions of use. -/
  conditions : Array ParameterLit
  deriving FromJson, ToJson, Repr

/-- A verified steam generator certificate. -/
structure VerifiedSteamGenerator where
  /-- The steam generator. -/
  generator : SteamGenerator
  /-- The tests. -/
  tests : List Validity.Point
  /-- The conditions of use. -/
  use : Validity.Point
  /-- The heat needed. -/
  needed : Rat
  /-- The range check uses the values of the calculation. -/
  computed : ("flow", generator.flow) ∈ use ∧ ("conductance", generator.cond) ∈ use ∧
    ("hot", generator.hot) ∈ use ∧ ("saturation", generator.sat) ∈ use
  /-- **Proof** of the check, range included. -/
  ok : generator.Check tests use needed

/-- Validate a raw steam generator certificate. -/
def verifySteamGenerator (c : SteamGeneratorLit) : Except String VerifiedSteamGenerator := do
  unless c.kind = "steam-generator" do
    throw s!"kind: expected \"steam-generator\", got \"{c.kind}\""
  checkVector "data" #[c.flow, c.conductance, c.hot, c.saturation, c.needed] 5
  let g : SteamGenerator := ⟨c.flow.toRat, c.conductance.toRat, c.hot.toRat, c.saturation.toRat⟩
  let needed := c.needed.toRat
  unless 0 < needed do throw "needed: must be positive"
  let tests ← parseTests c.tests
  let use ← parseConditions [("flow", g.flow), ("conductance", g.cond), ("hot", g.hot),
    ("saturation", g.sat)] c.conditions
  for x in use do
    unless decide (Validity.Between tests x.1 x.2) do
      throw (outOfRange tests x.1 x.2)
  if hu : ("flow", g.flow) ∈ use ∧ ("conductance", g.cond) ∈ use ∧ ("hot", g.hot) ∈ use ∧
      ("saturation", g.sat) ∈ use then
    if hs : g.Sound then
      if hr : Validity.InHull tests use then
        if hn : needed ≤ g.guaranteed then
          pure ⟨g, tests, use, needed, hu, hr, hs, hn⟩
        else throw s!"only {g.guaranteed} of heat is guaranteed, {needed} is needed"
      else throw "out of range: a parameter of the tests is missing"
    else throw "data: flow and conductance must be positive, and hot above saturation"
  else throw "conditions: internal error"

/-- `verifySteamGenerator` of a certificate's JSON value. -/
def verifySteamGeneratorOfJson (j : Json) : Except String VerifiedSteamGenerator := do
  let c ← fromJson? (α := SteamGeneratorLit) j
  verifySteamGenerator c

/-- Parse a JSON string and `verifySteamGenerator` it. -/
def verifySteamGeneratorJson (s : String) : Except String VerifiedSteamGenerator := do
  let j ← Json.parse s
  verifySteamGeneratorOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.ResourcesNuclearSteamGenerator

open Englib.Run Englib.Cert

/-- Checks `steam-generator` certificates. -/
def checkSteamGenerator : KindCheck := .custom fun kind contents report => do
  match verifySteamGeneratorJson contents with
  | .ok V =>
    let evidence := ["in range, the model and its conductance are right"]
    report true [("kind", kind), ("verdict", "enough-heat"), ("tests", V.tests.length),
      ("evidenceNeeded", toJson evidence)]
      (s!"  (enough heat, in the range of {V.tests.length} tests; " ++
        s!"evidence still needed: {evidence})")
  | .error e =>
    report false [("kind", kind), ("error", e)] s!": {e}"

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "steam-generator", check := checkSteamGenerator }]

end Englib.Cert.Kinds.ResourcesNuclearSteamGenerator
