/-
Copyright (c) 2027 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.Formula.Robust

/-!
# Exceedance probability certificates (JSON)

An `exceedance-probability` certificate: a `formula` as for `robust`, its `inputs`, each given
as `ranges` `lo` to `hi` with a probability `mass` (they add up to 1), a limit `low` or `high`,
whether the choices of the ranges are `independent`, and the bound `atMost` on the probability of
passing a limit. Without independence, `potentials` gives for every range of every input a number
`≥ 0` such that on every cell where a limit can be passed they add up to at least 1.

```json
{ "kind": "exceedance-probability",
  "formula": { "op": "add", "args": [ { "input": 0 }, { "input": 1 } ] },
  "inputs": [ { "name": "a", "ranges": [ { "lo": 0, "hi": 1, "mass": "9/10" },
                                        { "lo": 1, "hi": 3, "mass": "1/10" } ] },
              { "name": "b", "ranges": [ { "lo": 0, "hi": 1, "mass": "9/10" },
                                        { "lo": 1, "hi": 3, "mass": "1/10" } ] } ],
  "high": 5, "independent": true, "atMost": "1/100" }
```

## Main definitions

* `Cert.ExceedanceLit`, `Cert.VerifiedExceedance`, `Cert.verifyExceedanceJson`.

## Main statements

In `Englib.Cert.Core.Reliability.Exceedance.Meaning`:

* `Cert.VerifiedExceedance.independent_le`, `Cert.VerifiedExceedance.dependent_le`: **the
  probability of passing a limit is at most `atMost`**.

## Tags

certificate, JSON, uncertainty, probability box, random set, Fréchet, any dependence
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- One range of an input with its probability. -/
structure MassRangeLit where
  /-- Lowest value. -/
  lo : RatLit
  /-- Highest value. -/
  hi : RatLit
  /-- Probability of this range. -/
  mass : RatLit
  deriving FromJson, ToJson, Repr

/-- An uncertain input. -/
structure MassInputLit where
  /-- Name (for messages). -/
  name : String
  /-- Its ranges. -/
  ranges : Array MassRangeLit
  deriving FromJson, ToJson, Repr

/-- Raw (untrusted) certificate. -/
structure ExceedanceLit where
  /-- Must be `"exceedance-probability"`. -/
  kind : String
  /-- The formula (JSON tree). -/
  formula : Json
  /-- The inputs. -/
  inputs : Array MassInputLit
  /-- Lowest value allowed. -/
  low : Option RatLit := none
  /-- Highest value allowed. -/
  high : Option RatLit := none
  /-- Whether the choices of the ranges are independent. -/
  independent : Bool
  /-- The claimed bound on the probability. -/
  atMost : RatLit
  /-- Without independence: a number per range of each input. -/
  potentials : Option (Array (Array RatLit)) := none
  /-- How many times the checker may cut the ranges of one cell (default 4). -/
  split : Option Nat := none
  deriving FromJson, ToJson

/-- The ranges of one input with their probabilities. -/
abbrev MassRanges := List (Interval Rat × Rat)

/-- The cells: one range for each input, by their numbers. -/
def massCells : List MassRanges → List (List Nat)
  | [] => [[]]
  | x :: xs => (List.range x.length).flatMap fun i => (massCells xs).map (i :: ·)

/-- The box of a cell. -/
def cellBox : List MassRanges → List Nat → List (Interval Rat)
  | x :: xs, i :: c => (x.getD i (⟨0, 0⟩, 0)).1 :: cellBox xs c
  | _, _ => []

/-- The product of the probabilities of the ranges of a cell. -/
def cellMass : List MassRanges → List Nat → Rat
  | x :: xs, i :: c => (x.getD i (⟨0, 0⟩, 0)).2 * cellMass xs c
  | _, _ => 1

/-- The sum of the numbers of the ranges of a cell. -/
def cellPotential : List (List Rat) → List Nat → Rat
  | u :: us, i :: c => u.getD i 0 + cellPotential us c
  | _, _ => 0

/-- The mean of the numbers, over the inputs. -/
def meanPotential : List MassRanges → List (List Rat) → Rat
  | x :: xs, u :: us =>
    ((List.range x.length).map fun i => u.getD i 0 * (x.getD i (⟨0, 0⟩, 0)).2).sum +
      meanPotential xs us
  | _, _ => 0

/-- The cells on which the formula is not shown to stay within the limits. -/
def openCells (f : Formula) (low high : Option Rat) (depth : Nat) (xs : List MassRanges) :
    List (List Nat) :=
  (massCells xs).filter fun c => !robustOk f low high depth (cellBox xs c).toArray

/-- The largest number of cells a certificate may have. -/
def maxCells : Nat := 20000

/-- A verified `exceedance-probability` certificate. -/
structure VerifiedExceedance where
  /-- The formula. -/
  f : Formula
  /-- The inputs. -/
  inputs : List MassRanges
  /-- Lowest value allowed. -/
  low : Option Rat
  /-- Highest value allowed. -/
  high : Option Rat
  /-- Splitting depth. -/
  depth : Nat
  /-- The bound. -/
  atMost : Rat
  /-- The bound found. -/
  found : Rat
  /-- The number of cells where a limit may be passed. -/
  nOpen : Nat
  /-- The numbers per range, without independence. -/
  potentials : Option (List (List Rat))
  /-- **Proof**: the bound found is within the claim. -/
  within : found ≤ atMost
  /-- **Proof**, with independence: it is the probability of the open cells. -/
  product : potentials = none →
    found = ((openCells f low high depth inputs).map (cellMass inputs)).sum
  /-- **Proof**, without: the numbers are not negative, add up to 1 on every open cell, and have
  the bound found as mean. -/
  dual : ∀ u, potentials = some u → (u.all fun v => v.all fun q => decide (0 ≤ q)) = true ∧
    u.length = inputs.length ∧ found = meanPotential inputs u ∧
    ∀ c ∈ openCells f low high depth inputs, 1 ≤ cellPotential u c

/-- A number of a certificate, with a nonzero denominator. -/
def massRat (what : String) (q : RatLit) : Except String Rat := do
  if q.den == 0 then throw s!"{what}: zero denominator"
  pure q.toRat

/-- Validate a raw `exceedance-probability` certificate. -/
def verifyExceedance (c : ExceedanceLit) : Except String VerifiedExceedance := do
  unless c.kind = "exceedance-probability" do
    throw s!"kind: expected \"exceedance-probability\", got \"{c.kind}\""
  let f ← parseFormula c.formula
  let inputs ← c.inputs.toList.mapM fun x => do
    let what := s!"input \"{x.name}\""
    let ranges ← x.ranges.toList.mapM fun r => do
      let lo ← massRat what r.lo
      let hi ← massRat what r.hi
      let mass ← massRat what r.mass
      unless lo ≤ hi do throw s!"{what}: lo is above hi"
      unless 0 ≤ mass do throw s!"{what}: a probability is negative"
      pure ((⟨lo, hi⟩ : Interval Rat), mass)
    unless (ranges.map (·.2)).sum = 1 do throw s!"{what}: the probabilities do not add up to 1"
    pure ranges
  let count := inputs.foldl (fun n x => min (n * x.length) (maxCells + 1)) 1
  if maxCells < count then throw s!"inputs: more than {maxCells} cells: use fewer ranges"
  let low ← c.low.mapM (massRat "low")
  let high ← c.high.mapM (massRat "high")
  if low.isNone && high.isNone then throw "low, high: give at least one limit"
  let depth := c.split.getD 4
  if maxSplit < depth then throw s!"split: at most {maxSplit}"
  let atMost ← massRat "atMost" c.atMost
  let cells := openCells f low high depth inputs
  match c.independent, c.potentials with
  | true, none =>
    let found := (cells.map (cellMass inputs)).sum
    if h : found ≤ atMost then
      pure { f, inputs, low, high, depth, atMost, found, nOpen := cells.length, potentials := none
             within := h, product := fun _ => rfl, dual := fun u e => nomatch e }
    else throw s!"atMost: the cells where a limit may be passed have probability \
      {showShort found}, not at most {showShort atMost}: narrow the ranges, or raise atMost"
  | false, some p =>
    let u ← p.toList.mapM fun v => v.toList.mapM (massRat "potentials")
    if hn : (u.all fun v => v.all fun q => decide (0 ≤ q)) = true then
      if hl : u.length = inputs.length then
        if hc : (openCells f low high depth inputs).all
            (fun k => decide (1 ≤ cellPotential u k)) = true then
          let found := meanPotential inputs u
          if h : found ≤ atMost then
            pure { f, inputs, low, high, depth, atMost, found, nOpen := cells.length
                   potentials := some u, within := h, product := fun e => nomatch e
                   dual := fun u' e => by
                     cases e
                     exact ⟨hn, hl, rfl, fun k hk =>
                       of_decide_eq_true (List.all_eq_true.mp hc k hk)⟩ }
          else throw s!"atMost: the potentials give {showShort found}, not at most \
            {showShort atMost}"
        else
          let bad := (cells.filter fun k => decide (cellPotential u k < 1)).head?.getD []
          throw s!"potentials: they add up to less than 1 on the cell {bad}, where a limit may \
            be passed"
      else throw "potentials: one list for each input is needed"
    else throw "potentials: they must not be negative"
  | true, some _ => throw "potentials: only without independence"
  | false, none => throw "potentials: needed without independence"

/-- `verifyExceedance` of a certificate's JSON value. -/
def verifyExceedanceOfJson (j : Json) : Except String VerifiedExceedance := do
  verifyExceedance (← fromJson? (α := ExceedanceLit) j)

/-- Parse a JSON string and `verifyExceedance` it. -/
def verifyExceedanceJson (s : String) : Except String VerifiedExceedance := do
  let j ← Json.parse s
  verifyExceedanceOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CoreReliabilityExceedance

open Englib.Run Englib.Cert

/-- Checks `exceedance-probability` certificates. -/
def checkExceedance : KindCheck := .json fun j => do
  let V ← verifyExceedanceOfJson j
  let how := if V.potentials.isSome then "whatever the dependence between the inputs"
    else "the inputs' ranges being independent"
  pure ("probability-bounded",
    s!"  (a limit is passed with probability at most {showShort V.found}, {how}; \
      {V.nOpen} cells may pass it; ",
    ["each input is in one of its ranges with the probability given"] ++
      (if V.potentials.isSome then [] else ["the choices of the ranges are independent"]))

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "exceedance-probability", check := checkExceedance }]

end Englib.Cert.Kinds.CoreReliabilityExceedance
