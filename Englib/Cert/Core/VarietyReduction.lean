/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Core.VarietyReduction.Defs

/-!
# Variety reduction certificates (JSON)

A `variety-reduction` certificate claims that a few part types, chosen from a list of
candidates, serve every use, and that no choice of as many types is much cheaper:

```json
{ "kind": "variety-reduction", "properties": ["diameter", "length"],
  "types": [{"name": "", "values": [{}, {}], "unitCost": {}, "typeCost": {}}],
  "rules": [{"property": 0, "relation": "equal"}, {"property": 1, "relation": "atLeast"}],
  "uses": [{"name": "", "quantity": {}, "need": [{}, {}]}],
  "maxTypes": 20, "chosen": [0], "assign": [0], "prices": [{}], "typePrice": {} }
```

A rule compares one property of a type with the use's need for that rule: `atLeast`, `atMost`
or `equal`. `assign` gives the type of every use; `prices` (one per use) and `typePrice` are
the dual certificate of the lower bound (`VarietyReduction.Problem.DualOK`).

## Main definitions

* `Cert.VarietyReductionLit`, `Cert.VerifiedVarietyReduction`,
  `Cert.verifyVarietyReductionJson`.

## Main statements

In `Englib.Cert.Core.VarietyReduction.Meaning`:

* `Cert.VerifiedVarietyReduction.served`: every use gets a kept type that meets its rules.
* `Cert.VerifiedVarietyReduction.card_le`: at most `maxTypes` types are kept.
* `Cert.VerifiedVarietyReduction.lower_le`: **no choice of at most `maxTypes` types costs less
  than `lower`**.

## Tags

certificate, JSON, variety reduction, standardization, catalog, weak duality
-/

@[expose] public section

open Englib.Run Englib.VarietyReduction

namespace Englib.Cert

/-- A candidate part type (raw). -/
structure VarietyTypeLit where
  /-- Name, for messages. -/
  name : String
  /-- Its value of every property. -/
  values : Array RatLit
  /-- Cost of one part. -/
  unitCost : RatLit
  /-- Cost of keeping the type (stocking, ordering, handling): an estimate. -/
  typeCost : RatLit
  deriving FromJson, ToJson, Repr, Inhabited

/-- A rule (raw): property `property` of a type compared with the need, by `relation`
(`"atLeast"`, `"atMost"` or `"equal"`). -/
structure VarietyRuleLit where
  /-- Index of the property. -/
  property : Nat
  /-- `"atLeast"`, `"atMost"` or `"equal"`. -/
  relation : String
  deriving FromJson, ToJson, Repr, Inhabited

/-- A use of parts (raw). -/
structure VarietyUseLit where
  /-- Name, for messages. -/
  name : String
  /-- Number of parts. -/
  quantity : RatLit
  /-- Need, one per rule. -/
  need : Array RatLit
  deriving FromJson, ToJson, Repr, Inhabited

/-- Raw (untrusted) `variety-reduction` certificate. -/
structure VarietyReductionLit where
  /-- Must be `"variety-reduction"`. -/
  kind : String
  /-- Names of the properties of the types. -/
  properties : Array String
  /-- Candidate types. -/
  types : Array VarietyTypeLit
  /-- Rules. -/
  rules : Array VarietyRuleLit
  /-- Uses. -/
  uses : Array VarietyUseLit
  /-- Most types that may be kept. -/
  maxTypes : Nat
  /-- Indices of the types kept. -/
  chosen : Array Nat
  /-- Index of the type of every use. -/
  assign : Array Nat
  /-- Price of every use (dual certificate). -/
  prices : Array RatLit
  /-- Price of a type (dual certificate, at least 0). -/
  typePrice : RatLit
  /-- Index of a cheapest type per part of every use (with the tolerances). -/
  lightest : Option (Array Nat) := none
  /-- Largest extra cost of one use over its lightest type, as a share of the parts cost of the
  lightest design. -/
  perUseTolerance : Option RatLit := none
  /-- Largest extra cost of all uses, as a share of the parts cost of the lightest design. -/
  totalTolerance : Option RatLit := none
  deriving FromJson, ToJson, Repr

/-- A verified `variety-reduction` certificate. -/
structure VerifiedVarietyReduction where
  /-- Number of uses. -/
  d : Nat
  /-- Number of candidate types. -/
  T : Nat
  /-- Number of rules. -/
  r : Nat
  /-- The problem. -/
  problem : Problem d T r
  /-- Most types that may be kept. -/
  K : Nat
  /-- Types kept. -/
  chosen : Fin T → Bool
  /-- Type of every use. -/
  assign : Fin d → Fin T
  /-- Prices of the uses. -/
  prices : Fin d → Rat
  /-- Price of a type. -/
  typePrice : Rat
  /-- **Proof** that the choice serves every use with at most `K` types. -/
  feasible : problem.Feasible K chosen assign
  /-- **Proof** that the prices are a dual certificate. -/
  dual : problem.DualOK prices typePrice
  /-- The tolerances `(perUse, total)` on extra cost, if claimed. -/
  tolerance : Option (Rat × Rat)
  /-- A cheapest type of every use. -/
  light : Fin d → Fin T
  /-- **Proof** of the tolerances, when claimed. -/
  tol_spec : ∀ a b, tolerance = some (a, b) →
    problem.LightestQ light ∧ problem.WithinTolQ light assign a b

/-- The cost of the choice. -/
def VerifiedVarietyReduction.cost (V : VerifiedVarietyReduction) : Rat :=
  V.problem.cost V.chosen V.assign

/-- The lower bound of the cost of every choice of at most `K` types. -/
def VerifiedVarietyReduction.lower (V : VerifiedVarietyReduction) : Rat :=
  Problem.lower V.K V.prices V.typePrice

/-- Read a relation. -/
def parseRelation (k : Nat) (s : String) : Except String Relation :=
  match s with
  | "atLeast" => pure .atLeast
  | "atMost" => pure .atMost
  | "equal" => pure .equal
  | _ => throw s!"rules[{k}]: relation \"{s}\" is not atLeast, atMost or equal"

/-- Words for a relation, in messages. -/
def relationWords : Relation → String
  | .atLeast => "at least"
  | .atMost => "at most"
  | .equal => "exactly"

/-- Validate a raw `variety-reduction` certificate. -/
def verifyVarietyReduction (c : VarietyReductionLit) :
    Except String VerifiedVarietyReduction := do
  unless c.kind = "variety-reduction" do
    throw s!"kind: expected \"variety-reduction\", got \"{c.kind}\""
  let d := c.uses.size
  let T := c.types.size
  let r := c.rules.size
  let np := c.properties.size
  if d = 0 ∨ T = 0 then throw "uses, types: none given"
  for t in c.types, k in [0:T] do
    checkVector s!"types[{k}].values" t.values np
    checkVector s!"types[{k}] costs" #[t.unitCost, t.typeCost] 2
  for u in c.uses, k in [0:d] do
    checkVector s!"uses[{k}].need" u.need r
    checkVector s!"uses[{k}].quantity" #[u.quantity] 1
  let mut rels : Array Relation := #[]
  for ru in c.rules, k in [0:r] do
    unless ru.property < np do
      throw s!"rules[{k}]: property {ru.property} out of range ({np} properties)"
    rels := rels.push (← parseRelation k ru.relation)
  checkVector "prices" c.prices d
  checkVector "typePrice" #[c.typePrice] 1
  for t in c.chosen do
    unless t < T do throw s!"chosen: type {t} out of range ({T} types)"
  unless c.assign.size = d do throw s!"assign: expected {d} entries, got {c.assign.size}"
  for t in c.assign, i in [0:d] do
    unless t < T do throw s!"assign[{i}]: type {t} out of range ({T} types)"
  if hT : 0 < T then
    let P : Problem d T r :=
      { qty := fun i => c.uses[i].quantity.toRat
        need := fun i k => c.uses[i].need.getD k default |>.toRat
        rel := fun k => rels.getD k .atLeast
        value := fun t k => c.types[t].values.getD (c.rules[k].property) default |>.toRat
        unit := fun t => c.types[t].unitCost.toRat
        fixed := fun t => c.types[t].typeCost.toRat }
    let keep : Array Bool := c.chosen.foldl (fun a t => a.setIfInBounds t true)
      (Array.replicate T false)
    let chosen : Fin T → Bool := fun t => keep.getD t false
    let assign : Fin d → Fin T := fun i =>
      if h : c.assign.getD i 0 < T then ⟨_, h⟩ else ⟨0, by omega⟩
    let v : Fin d → Rat := fun i => c.prices[i]!.toRat
    let lam := c.typePrice.toRat
    let tname (t : Fin T) := c.types[t].name
    let lightA := c.lightest.getD #[]
    let light : Fin d → Fin T := fun i =>
      if h : lightA.getD i 0 < T then ⟨_, h⟩ else ⟨0, by omega⟩
    let tol : {o : Option (Rat × Rat) // ∀ a b, o = some (a, b) →
        P.LightestQ light ∧ P.WithinTolQ light assign a b} ←
      match c.perUseTolerance, c.totalTolerance with
      | none, none => pure ⟨none, fun _ _ h => by cases h⟩
      | some a, some b => do
        checkVector "perUseTolerance, totalTolerance" #[a, b] 2
        unless lightA.size = d do
          throw s!"lightest: expected {d} entries (one per use), got {lightA.size}"
        for t in lightA, i in [0:d] do
          unless t < T do throw s!"lightest[{i}]: type {t} out of range ({T} types)"
        let base := P.partsCost light
        if h : P.LightestQ light ∧ P.TolAtQ base light assign a.toRat b.toRat then
          pure ⟨some (a.toRat, b.toRat), fun x y e => by cases e; exact h⟩
        else
          for i in List.finRange d do
            let w := s!"uses[{i.val}] \"{c.uses[i].name}\""
            unless decide (P.Allowed i (light i)) do
              throw s!"{w}: its lightest type \"{tname (light i)}\" may not serve it"
            for t in List.finRange T do
              if decide (P.Allowed i t ∧ P.unit t < P.unit (light i)) then
                throw s!"{w}: type \"{tname t}\" is cheaper per part than its lightest type \
                  \"{tname (light i)}\""
            unless decide (0 ≤ P.qty i) do throw s!"{w}: its quantity is negative"
            let extra := P.qty i * P.unit (assign i) - P.qty i * P.unit (light i)
            unless decide (extra ≤ a.toRat * base) do
              throw s!"{w}: type \"{tname (assign i)}\" costs {showShort extra} more than its \
                lightest type, above perUseTolerance × the lightest design \
                ({showShort (a.toRat * base)})"
          throw s!"the extra cost of all uses, {showShort (P.partsCost assign - base)}, is above \
            totalTolerance × the lightest design ({showShort (b.toRat * base)})"
      | _, _ => throw "perUseTolerance, totalTolerance: give both or neither"
    if hf : P.Feasible c.maxTypes chosen assign then
      if hd : P.DualOK v lam then
        pure ⟨d, T, r, P, c.maxTypes, chosen, assign, v, lam, hf, hd, tol.1, light, tol.2⟩
      else
        unless decide (0 ≤ lam) do throw "typePrice: must not be negative"
        for t in List.finRange T do
          let got := sumQ fun i => P.excess v i t
          unless decide (got ≤ P.fixed t + lam) do
            throw s!"prices: type \"{tname t}\" collects {showShort got} from the uses it may \
              serve, above its cost of being kept plus the type price \
              ({showShort (P.fixed t + lam)}): the prices do not prove a lower bound"
        throw "prices: not a dual certificate"
    else
      for i in List.finRange d do
        let t := assign i
        let w := s!"uses[{i.val}] \"{c.uses[i].name}\""
        unless chosen t do throw s!"{w}: its type \"{tname t}\" is not among the chosen types"
        for k in List.finRange r do
          unless decide ((P.rel k).Holds (P.value t k) (P.need i k)) do
            let pn := c.properties.getD c.rules[k].property "?"
            throw s!"{w}: type \"{tname t}\" has {pn} {showShort (P.value t k)}, but the use \
              needs {relationWords (P.rel k)} {showShort (P.need i k)} (rules[{k.val}])"
      throw s!"chosen: {count chosen} types are kept, more than maxTypes = {c.maxTypes}"
  else throw "types: none given"

/-- `verifyVarietyReduction` of a certificate's JSON value. -/
def verifyVarietyReductionOfJson (j : Json) : Except String VerifiedVarietyReduction := do
  let c ← fromJson? (α := VarietyReductionLit) j
  verifyVarietyReduction c

/-- Parse a JSON string and `verifyVarietyReduction` it. -/
def verifyVarietyReductionJson (s : String) : Except String VerifiedVarietyReduction := do
  let j ← Json.parse s
  verifyVarietyReductionOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CoreVarietyReduction

open Englib.Run Englib.Cert

/-- Checks `variety-reduction` certificates. -/
def checkVarietyReduction : KindCheck := .json fun j => do
  let V ← verifyVarietyReductionOfJson j
  let gap := if 0 < V.cost then (V.cost - V.lower) / V.cost * 100 else 0
  let tol := match V.tolerance with
    | some (a, b) => s!"; extra cost over the lightest parts within {showShort (a * 100)}% per \
        use and {showShort (b * 100)}% in all"
    | none => ""
  pure ("reduced",
    s!"  ({VarietyReduction.count V.chosen} of {V.T} types kept, at most {V.K}; cost \
      {showDec V.cost 2}; no choice of at most {V.K} types costs less than \
      {showDec V.lower 2}, so this one is within {showDecUp gap 2}% of the cheapest{tol}; ",
    ["the rules say when a type may serve a use (fit, strength, the structure's own checks)",
      "the costs, including the cost of keeping a type, are the right estimates"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "variety-reduction", check := checkVarietyReduction }]

end Englib.Cert.Kinds.CoreVarietyReduction
