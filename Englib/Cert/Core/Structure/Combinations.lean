/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Core.Structure.Envelope.Defs

/-!
# Load combination certificates (JSON)

A `combinations` certificate claims that a linear structure holds under every combination of
actions. For each check point `j` (a section, a member, a joint) and each action `i` (dead load,
live load, wind), `effects[j][i]` is the result of the action alone (from a linear analysis). Each
action enters with a factor between `low[i]` and `high[i]`.

```json
{ "kind": "combinations", "effects": [[]], "low": [], "high": [], "capacity": [] }
```

The factor ranges come from the standard followed; the capacities from the design checks of each
point (the same capacity in both directions).

## Main definitions

* `Cert.CombinationsLit`, `Cert.VerifiedCombinations`, `Cert.verifyCombinationsJson`.

## Main statements

* `Cert.VerifiedCombinations.holds`: **for every combination and every point,
  `|∑ γᵢ aⱼᵢ| ≤ Cⱼ`**.

## Tags

certificate, JSON, load combination, envelope, partial factors
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure CombinationsLit where
  /-- Must be `"combinations"`. -/
  kind : String
  /-- Effect of each action alone at each point (points × actions). -/
  effects : Array (Array RatLit)
  /-- Lowest factor of each action. -/
  low : Array RatLit
  /-- Highest factor of each action. -/
  high : Array RatLit
  /-- Capacity at each point. -/
  capacity : Array RatLit
  deriving FromJson, ToJson, Repr

/-- A verified load combination certificate. -/
structure VerifiedCombinations where
  /-- Points. -/
  p : Nat
  /-- Actions. -/
  a : Nat
  /-- Effects. -/
  E : Fin p → Fin a → Rat
  /-- Lowest factors. -/
  lo : Fin a → Rat
  /-- Highest factors. -/
  hi : Fin a → Rat
  /-- Capacities. -/
  C : Fin p → Rat
  /-- **Proof** of the check. -/
  ok : ∀ j, Envelope.worstQ lo hi (E j) ≤ C j ∧ -C j ≤ Envelope.bestQ lo hi (E j)

/-- Validate a raw `combinations` certificate. -/
def verifyCombinations (c : CombinationsLit) : Except String VerifiedCombinations := do
  unless c.kind = "combinations" do throw s!"kind: expected \"combinations\", got \"{c.kind}\""
  let p := c.capacity.size
  let a := c.low.size
  if p = 0 ∨ a = 0 then throw "capacity, low: no point or no action given"
  checkMatrix "effects" c.effects p a
  checkVector "low" c.low a
  checkVector "high" c.high a
  checkVector "capacity" c.capacity p
  let E : Fin p → Fin a → Rat := fun j i => entry c.effects j i
  let lo : Fin a → Rat := fun i => vecEntry c.low i
  let hi : Fin a → Rat := fun i => vecEntry c.high i
  let C : Fin p → Rat := fun j => vecEntry c.capacity j
  for i in List.finRange a do
    unless decide (lo i ≤ hi i) do throw s!"action {i.val + 1}: low is above high"
  if h : ∀ j, Envelope.worstQ lo hi (E j) ≤ C j ∧ -C j ≤ Envelope.bestQ lo hi (E j) then
    pure ⟨p, a, E, lo, hi, C, h⟩
  else
    for j in List.finRange p do
      let w := max (Envelope.worstQ lo hi (E j)) (-Envelope.bestQ lo hi (E j))
      unless decide (w ≤ C j) do
        throw s!"point {j.val + 1}: the worst combination gives {showDecUp w 3}; the capacity is {
          showDec (C j) 3}"
    throw "a point fails the check"

/-- `verifyCombinations` of a certificate's JSON value. -/
def verifyCombinationsOfJson (j : Json) : Except String VerifiedCombinations := do
  let c ← fromJson? (α := CombinationsLit) j
  verifyCombinations c

/-- Parse a JSON string and `verifyCombinations` it. -/
def verifyCombinationsJson (s : String) : Except String VerifiedCombinations := do
  let j ← Json.parse s
  verifyCombinationsOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CoreCombinations

open Englib.Run Englib.Cert

/-- Checks `combinations` certificates. -/
def checkCombinations : KindCheck := .json fun j => do
  let V ← verifyCombinationsOfJson j
  pure ("all-combinations",
    s!"  ({V.p} points, {V.a} actions; ",
    ["effects from a linear analysis of the structure",
      "factor ranges from the standard followed",
      "capacities from the design checks"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "combinations", check := checkCombinations }]

end Englib.Cert.Kinds.CoreCombinations
