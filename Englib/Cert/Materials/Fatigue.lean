/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Materials.Fatigue.Defs

/-!
# Fatigue certificates (JSON)

A `fatigue` certificate claims that the damage of a history of repeated loads is within a limit.
**Outside the tests it is refused.**

```json
{ "kind": "fatigue", "constant": {}, "slope": 3, "limit": {},
  "history": [{"stress": {}, "cycles": {}}],
  "tests": [[{"name": "stress", "value": {}}]], "conditions": [] }
```

## Main definitions

* `Cert.FatigueLit`, `Cert.VerifiedFatigue`, `Cert.verifyFatigueJson`.

## Main statements

* `Cert.VerifiedFatigue.damage_le`: the damage is within the limit.

## Implementation notes

The life at the stress range `S` is `constant / S ^ slope`. Every stress range of the history is
compared with the parameter `stress` of the tests.

## Tags

certificate, fatigue, range of validity, JSON
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- A number of cycles at a stress range (raw). -/
structure CyclesLit where
  /-- Stress range. -/
  stress : RatLit
  /-- Number of cycles. -/
  cycles : RatLit
  deriving FromJson, ToJson, Repr

/-- Raw (untrusted) fatigue certificate. -/
structure FatigueLit where
  /-- Must be `"fatigue"`. -/
  kind : String
  /-- Constant of the curve. -/
  constant : RatLit
  /-- Slope of the curve. -/
  slope : Nat
  /-- Largest allowed damage. -/
  limit : RatLit
  /-- The loads. -/
  history : Array CyclesLit
  /-- Parameters of each test. -/
  tests : Array (Array ParameterLit)
  /-- Other conditions of use. -/
  conditions : Array ParameterLit
  deriving FromJson, ToJson, Repr

/-- A verified fatigue certificate. -/
structure VerifiedFatigue where
  /-- The curve. -/
  curve : Fatigue.Curve
  /-- The tests. -/
  tests : List Validity.Point
  /-- Conditions of use other than the stress. -/
  others : Validity.Point
  /-- The loads. -/
  history : List (Rat × Rat)
  /-- The limit. -/
  limit : Rat
  /-- **Proof** of the check, range included. -/
  ok : Fatigue.Check curve tests others history limit

/-- Validate a raw fatigue certificate. -/
def verifyFatigue (c : FatigueLit) : Except String VerifiedFatigue := do
  unless c.kind = "fatigue" do throw s!"kind: expected \"fatigue\", got \"{c.kind}\""
  checkVector "data" #[c.constant, c.limit] 2
  for x in c.history, i in [0:c.history.size] do
    checkVector s!"history[{i}]" #[x.stress, x.cycles] 2
  let k : Fatigue.Curve := ⟨c.constant.toRat, c.slope⟩
  let limit := c.limit.toRat
  let history := c.history.toList.map fun x => (x.stress.toRat, x.cycles.toRat)
  if h1 : 0 < k.C ∧ history ≠ [] then
    let tests ← parseTests c.tests
    -- `stress` is computed: the file may not give it as a condition
    let others := (← parseConditions [("stress", 0)] c.conditions).drop 1
    for x in others do
      unless decide (Validity.Between tests x.1 x.2) do
        throw (outOfRange tests x.1 x.2)
    for x in history do
      unless 0 < x.1 ∧ 0 ≤ x.2 do throw "history: a stress or a number of cycles has a wrong sign"
      unless decide (Validity.Between tests "stress" x.1) do
        throw (outOfRange tests "stress" x.1)
    if h2 : ∀ x ∈ history, 0 < x.1 ∧ 0 ≤ x.2 ∧
        Validity.InHull tests (("stress", x.1) :: others) then
      if h3 : Fatigue.damage k history ≤ limit then
        pure ⟨k, tests, others, history, limit, h1, h2, h3⟩
      else
        -- the damage grows in proportion to the number of cycles
        let dmg := Fatigue.damage k history
        throw s!"the damage {showShort dmg} is above the limit {showShort limit}\
          {beyondText dmg limit}. Fix: at most \
          {showShort (roundSig (limit / dmg * 100) false)}% of the cycles at every stress \
          level, or lower stresses"
    else throw "out of range: a parameter of the tests is missing"
  else throw "data: the constant must be positive and the history must not be empty"

/-- `verifyFatigue` of a certificate's JSON value. -/
def verifyFatigueOfJson (j : Json) : Except String VerifiedFatigue := do
  let c ← fromJson? (α := FatigueLit) j
  verifyFatigue c

/-- Parse a JSON string and `verifyFatigue` it. -/
def verifyFatigueJson (s : String) : Except String VerifiedFatigue := do
  let j ← Json.parse s
  verifyFatigueOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.MaterialsFatigue

open Englib.Run Englib.Cert

/-- Checks `fatigue` certificates. -/
def checkFatigue : KindCheck := .custom fun kind contents report => do
  match verifyFatigueJson contents with
  | .ok V =>
    let evidence := ["the curve is a safe one for this part (welds, corrosion, mean stress)",
      "the history contains every load", "the damage rule (Palmgren-Miner) and its limit"]
    report true [("kind", kind), ("verdict", "damage-within-limit"),
      ("tests", V.tests.length), ("evidenceNeeded", toJson evidence)]
      (s!"  (damage within {V.limit}, in the range of {V.tests.length} tests; " ++
        s!"evidence still needed: {evidence})")
  | .error e =>
    report false [("kind", kind), ("error", e)] s!": {e}"

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "fatigue", check := checkFatigue }]

end Englib.Cert.Kinds.MaterialsFatigue
