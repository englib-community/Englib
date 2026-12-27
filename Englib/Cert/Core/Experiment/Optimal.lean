/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.Experiment
public import Englib.Core.Experiment.Optimal.Defs

/-!
# Certificates: how far a plan of tests is from the best (JSON)

An `optimal-design` certificate holds a linear model, a plan (points and how many tests, or which
share of them, at each) and the domain where tests may be made. The claim: no plan on the domain is
better by more than the `efficiency` says (`Englib.Core.Experiment.Optimal`).

```json
{ "kind": "optimal-design",
  "factors": [ {"name": "x", "low": -1, "high": 1} ],
  "model": [[], ["x"], ["x", "x"]],
  "tests": [ {"at": [-1], "times": 1}, {"at": [0], "times": 1}, {"at": [1], "times": 1} ],
  "efficiency": 1 }
```

* `model`: the terms, each a list of factors: `[]` the mean, `["x"]` a slope, `["x", "x"]` a
  curvature, `["x", "y"]` an interaction.
* `tests`: the points, and the number of tests at each (`times`), or any positive numbers in the
  same proportion.
* The domain: the box from `low` to `high` of each factor, or the list `candidates` of points.
* `cells` (for a box): the box cut into cells for the proof, in preorder: `[factor, value]` cuts a
  cell, first the part below, then the part above; `0` is a cell. Left out, it is one cell. For a
  factor that the model and the plan see through its square only, the value is that of the square.

## Main definitions

* `Cert.OptimalLit`, `Cert.VerifiedOptimal`, `Cert.verifyOptimalJson`.

## Main statements

In `Englib.Cert.Core.Experiment.Optimal.Meaning`: `Cert.VerifiedOptimal.det_le`, `spread_le`,
`exists_spread_ge`.

## Tags

certificate, JSON, optimal design, D-optimal, G-optimal, efficiency, response surface
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

open Englib.Experiment Englib.Optimal Plans

/-- The most coefficients to compute for one certificate. A limit of this library, for time only:
about a minute. -/
def optimalWorkMax : Nat := 5000000

/-- A factor, with its interval when the domain is a box. -/
structure OptimalFactorLit where
  /-- Its name. -/
  name : String
  /-- The least level. -/
  low : Option RatLit := none
  /-- The greatest level. -/
  high : Option RatLit := none
  deriving FromJson, ToJson

/-- The tests at one point. -/
structure OptimalTestLit where
  /-- The level of each factor. -/
  «at» : Array RatLit
  /-- How many tests are made there, or a number in proportion. -/
  times : RatLit
  deriving FromJson, ToJson

/-- Raw (untrusted) `optimal-design` certificate. -/
structure OptimalLit where
  /-- Must be `"optimal-design"`. -/
  kind : String
  /-- The factors. -/
  factors : Array OptimalFactorLit
  /-- The terms of the model, each a list of factors. -/
  model : Array (Array String)
  /-- The points of the plan. -/
  tests : Array OptimalTestLit
  /-- The points where tests may be made (left out: the box). -/
  candidates : Option (Array (Array RatLit)) := none
  /-- The cells of the box, in preorder (left out: one). -/
  cells : Option (Array Json) := none
  /-- The claimed efficiency, above 0 and at most 1. -/
  efficiency : RatLit
  deriving FromJson, ToJson

/-- A verified `optimal-design` certificate. -/
structure VerifiedOptimal where
  /-- The names of the factors. -/
  names : Array String
  /-- The model, the plan, the domain and the claim. -/
  P : Optimal.Problem
  /-- **Proof** of the check. -/
  ok : P.check = true

namespace Plans

/-- The cells of the box, from their preorder list, read from its end. -/
def readCells (n : Nat) (nodes : Array Json) : Except String Cells := do
  let mut stack : List Cells := []
  for r in [0:nodes.size] do
    let i := nodes.size - 1 - r
    match nodes.getD i .null with
    | .arr a =>
      let [j, v] := a.toList | throw s!"cells[{i}]: a cut is [factor, value]"
      let j ← (fromJson? (α := Nat) j).mapError (s!"cells[{i}]: " ++ ·)
      let v ← (fromJson? (α := RatLit) v).mapError (s!"cells[{i}]: " ++ ·)
      unless j < n do throw s!"cells[{i}]: factor {j}, of 0 to {n - 1}"
      checkVector s!"cells[{i}]" #[v] 1
      let p :: q :: rest := stack | throw s!"cells[{i}]: a cut must be followed by its two parts"
      stack := .cut j v.toRat p q :: rest
    | _ => stack := .leaf :: stack
  let [c] := stack | throw "cells: one tree of cells, in preorder"
  pure c

/-- The number of cells. -/
def cellCount : Cells → Nat
  | .leaf => 1
  | .cut _ _ p q => cellCount p + cellCount q

/-- The first cell where the proof fails. -/
def failingCell (p : MvPoly) : Cells → List (Rat × Rat) → Option (List (Rat × Rat))
  | .leaf, B => if nonnegOn B p then none else some B
  | .cut j v l r, B =>
    let c := B.getD j (0, 0)
    (failingCell p l (B.set j (c.1, v))).orElse fun _ => failingCell p r (B.set j (v, c.2))

/-- A share as a percentage. -/
def percent (q : Rat) : String := showDec (100 * q) 2 ++ "%"

/-- The most factors for which a refusal looks at the corners and middles of the box. -/
def cornersMax : Nat := 6

/-- Why the claim on the domain is not proved. -/
def domainWhy (names : Array String) (P : Optimal.Problem) : String :=
  let bound := (P.model.size : Rat) / P.eff
  match P.domain with
  | .points l =>
    let (x, d) := l.foldl (fun (s : List Rat × Rat) x =>
      let d := P.spread x
      if s.2 < d then (x, d) else s) ([], 0)
    s!"at the candidate {x}, f(x)ᵀ M⁻¹ f(x) is {exactText d}: this shows an efficiency of \
      {percent (P.model.size / d)}, not {percent P.eff}"
  | .box B c =>
    let S := evenVars P.k P.gap
    match failingCell (P.gap.map fun t => (t.1, halve S t.2)) c (sqBox S B) with
    | none => "the check failed"
    | some C =>
      let cell := ", ".intercalate (((names.toList.zip S).zip C).map fun ((n, s), c) =>
        s!"{n}{if s then "^2" else ""} from {showShort c.1} to {showShort c.2}")
      let corners := if P.k > cornersMax then [] else B.foldr (fun c l => l.flatMap fun x =>
        [c.1 :: x, (c.1 + c.2) / 2 :: x, c.2 :: x]) [[]]
      match corners.find? fun x => bound < P.spread x with
      | some x => s!"at {x}, f(x)ᵀ M⁻¹ f(x) is {exactText (P.spread x)}, above p / efficiency = \
          {exactText bound}: the claim is too high"
      | none => notProved s!"the bound {exactText bound} on f(x)ᵀ M⁻¹ f(x) is not shown in the \
          cell {cell}: cut it, or claim a lower efficiency"

end Plans

/-- Validate a raw `optimal-design` certificate. -/
def verifyOptimal (c : OptimalLit) : Except String VerifiedOptimal := do
  unless c.kind = "optimal-design" do
    throw s!"kind: expected \"optimal-design\", got \"{c.kind}\""
  let names := c.factors.map (·.name)
  let k := names.size
  noneTwice "factors" id names
  if c.tests.isEmpty then throw "tests: at least one"
  if c.model.isEmpty then throw "model: at least one term"
  let model ← c.model.mapIdxM fun i t => readTerm s!"model[{i}]" names t
  let mut total : Rat := 0
  for t in c.tests, i in [0:c.tests.size] do
    checkVector s!"tests[{i}].at" t.at k
    checkVector s!"tests[{i}].times" #[t.times] 1
    unless 0 < t.times.toRat do throw s!"tests[{i}].times: above 0"
    total := total + t.times.toRat
  let tests := c.tests.map fun t => (t.at.map RatLit.toRat).toList
  checkVector "efficiency" #[c.efficiency] 1
  let eff := c.efficiency.toRat
  unless 0 < eff && eff ≤ 1 do throw "efficiency: above 0 and at most 1"
  let p := model.size
  let domain ← match c.candidates with
    | some l => do
      if c.cells.isSome then throw "cells: they go with a box, not with candidates"
      for x in l, i in [0:l.size] do checkVector s!"candidates[{i}]" x k
      if optimalWorkMax < l.size * p * p then
        throw s!"candidates: too many ({l.size} points and {p} terms)"
      let l := (l.map fun x => (x.map RatLit.toRat).toList).toList
      for x in tests, i in [0:tests.size] do
        unless l.contains x do throw s!"tests[{i}]: its point is not one of the candidates"
      pure (Domain.points l)
    | none => do
      let B ← c.factors.mapIdxM fun j f => do
        let (some a, some b) := (f.low, f.high)
          | throw s!"factors[{j}]: give low and high, or a list of candidates"
        checkVector s!"factors[{j}]" #[a, b] 2
        unless a.toRat ≤ b.toRat do throw s!"factors[{j}]: high is below low"
        pure (a.toRat, b.toRat)
      for x in tests, i in [0:tests.size] do
        for v in x, r in B, j in [0:k] do
          unless r.1 ≤ v && v ≤ r.2 do
            throw s!"tests[{i}].at[{j}]: {showShort v} is outside the domain"
      pure (Domain.box B.toList (← match c.cells with
        | none => pure .leaf
        | some a => readCells k a))
  let P : Optimal.Problem := {
    k, model, tests, eff, domain, inv := #[]
    weights := c.tests.map fun t => t.times.toRat / total }
  let X := table tests model
  let some inv := invertQ? <| (Array.finRange p).map fun a => (Array.finRange p).map (P.info X a)
    | throw "tests: they cannot fit the model, some effects cannot be told apart (a \
        design-of-experiments certificate says which)"
  let P := { P with inv }
  if let .box _ cs := P.domain then
    let q := P.gap
    let most (j : Nat) := q.foldl (fun m t => max m (t.2.getD j 0)) 0
    let work := (List.range k).foldl (fun n j => n * (most j + 1)) (cellCount cs)
    if optimalWorkMax < work then
      throw s!"this certificate asks for {work} coefficients, above the limit of {optimalWorkMax}: \
        use fewer cells, or a list of candidates"
  if h : P.check = true then return ⟨names, P, h⟩ else throw (domainWhy names P)

/-- `verifyOptimal` of a certificate's JSON value. -/
def verifyOptimalOfJson (j : Json) : Except String VerifiedOptimal := do
  verifyOptimal (← fromJson? (α := OptimalLit) j)

/-- Parse a JSON string and `verifyOptimal` it. -/
def verifyOptimalJson (s : String) : Except String VerifiedOptimal := do
  verifyOptimalOfJson (← Json.parse s)

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CoreExperimentOptimal

open Englib.Run Englib.Cert Englib.Cert.Plans Englib.Optimal

/-- Checks `optimal-design` certificates. -/
def checkOptimal : KindCheck := .json fun j => do
  let V ← verifyOptimalOfJson j
  let P := V.P
  let where_ := match P.domain with
    | .points l => s!"the {l.length} candidates"
    | .box _ c => s!"the box (cells: {cellCount c})"
  pure ("proved", s!"  (D-efficiency and G-efficiency at least {percent P.eff}, against every plan \
      on {where_}; {P.model.size} terms, tests at {P.tests.size} points; ",
    ["the model has all the terms that matter: " ++
      ", ".intercalate (P.model.toList.map (termText V.names)),
      "the errors of the tests have mean 0 and the same variance everywhere, and are not \
        correlated",
      "each point has its share of the tests, as given"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "optimal-design", check := checkOptimal,
    help := "  kind = optimal-design: how far a plan of tests is from the best one for a\n" ++
      "    linear model on a domain (D- and G-efficiency)\n" }]

end Englib.Cert.Kinds.CoreExperimentOptimal
