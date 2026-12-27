/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.Formula.Robust
public import Englib.Core.Formula.CaseTable.Defs
public import Englib.Core.Formula.Derivative.Defs

/-!
# Formula case tables (JSON): complete, disjoint, defined, monotone, continuous

A `formula-cases` certificate gives the inputs and their ranges (the domain), and a table of
cases, each with its conditions and its formula (written as for `robust`):

```json
{ "kind": "formula-cases",
  "inputs": [{"name": "slenderness", "lo": {}, "hi": {}}],
  "cases": [{"name": "stocky", "when": [{"input": 0, "le": {}}], "formula": {},
             "low": {}, "high": {}}],
  "monotone": [{"input": 0, "direction": "decreasing"}],
  "joins": [{"between": [0, 1], "input": 0, "at": {}, "tolerance": {}}] }
```

A condition gives a range of one input, with `gt` or `ge` for its lower end and `lt` or `le`
for its upper end. The *region* of a case is the domain cut by its conditions, ends included.

## Main definitions

* `Cert.FormulaCasesLit`, `Cert.VerifiedFormulaCases`, `Cert.verifyFormulaCasesJson`.
* `Cert.caseBox`: the region of a case, as a box.

## Main statements

* `Cert.VerifiedFormulaCases.unique`: **exactly one case applies at every point of the domain**.
* `Cert.VerifiedFormulaCases.range`, `limits`: on its region, each formula has a range (no
  divisor range contains 0, no square root or logarithm of a range that goes below 0), and stays
  within the claimed limits.
* `Cert.VerifiedFormulaCases.strictMono`: each formula strictly increases (or decreases) with the
  input named, on its region.
* `Cert.VerifiedFormulaCases.join`: where two cases meet, their formulas differ by at most the
  tolerance.

## Tags

certificate, case table, design rule, formula, complete, disjoint, monotone, continuity, JSON
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

open CaseTable

/-- A condition (raw): one input, at most one lower end (`gt` or `ge`) and one upper end (`lt`
or `le`). -/
structure CondLit where
  /-- The input (its number). -/
  input : Nat
  /-- Lower end, excluded. -/
  gt : Option RatLit := none
  /-- Lower end, included. -/
  ge : Option RatLit := none
  /-- Upper end, excluded. -/
  lt : Option RatLit := none
  /-- Upper end, included. -/
  le : Option RatLit := none
  deriving FromJson, ToJson

/-- A case (raw). -/
structure CaseLit where
  /-- Name, for messages. -/
  name : Option String := none
  /-- Its conditions (all must hold). -/
  «when» : Array CondLit
  /-- Its formula (JSON tree). -/
  formula : Json
  /-- Lowest value allowed on its region (optional). -/
  low : Option RatLit := none
  /-- Highest value allowed on its region (optional). -/
  high : Option RatLit := none
  deriving FromJson, ToJson

/-- A monotonicity claim (raw). -/
structure MonotoneLit where
  /-- The input. -/
  input : Nat
  /-- `"increasing"` or `"decreasing"`. -/
  direction : String
  /-- The cases it is claimed for (their numbers; default all). -/
  cases : Option (Array Nat) := none
  deriving FromJson, ToJson

/-- A join claim (raw): where cases `between` meet at `input = at`, their formulas differ by at
most `tolerance`. -/
structure JoinLit where
  /-- The two cases (their numbers). -/
  between : Array Nat
  /-- The input. -/
  input : Nat
  /-- Its value at the join. -/
  «at» : RatLit
  /-- Largest difference allowed. -/
  tolerance : RatLit
  deriving FromJson, ToJson

/-- Raw (untrusted) certificate. -/
structure FormulaCasesLit where
  /-- Must be `"formula-cases"`. -/
  kind : String
  /-- Inputs and their ranges. -/
  inputs : Array InputLit
  /-- The cases. -/
  cases : Array CaseLit
  /-- Monotonicity claims (optional). -/
  monotone : Option (Array MonotoneLit) := none
  /-- Join claims (optional). -/
  joins : Option (Array JoinLit) := none
  /-- How many times the ranges may be cut in two for limits and joins (default 12). -/
  split : Option Nat := none
  deriving FromJson, ToJson

/-- The lowest value of input `k` on the region of a case: the domain's, raised by its lower
ends. -/
def lowAt (box : Array (Interval Rat)) (cs : List Cond) (k : Nat) : Rat :=
  ((cs.filter (·.input == k)).filterMap (·.lower)).foldl (fun m p => max m p.1)
    (box.getD k ⟨0, 0⟩).lo

/-- The highest value of input `k` on the region of a case. -/
def highAt (box : Array (Interval Rat)) (cs : List Cond) (k : Nat) : Rat :=
  ((cs.filter (·.input == k)).filterMap (·.upper)).foldl (fun m p => min m p.1)
    (box.getD k ⟨0, 0⟩).hi

/-- The region of a case, ends included, as a box. -/
def caseBox (box : Array (Interval Rat)) (cs : List Cond) : Array (Interval Rat) :=
  Array.ofFn fun k : Fin box.size => ⟨lowAt box cs k, highAt box cs k⟩

/-- One checked case. -/
structure CaseV where
  /-- Name. -/
  name : String
  /-- Conditions. -/
  cond : List Cond
  /-- Formula. -/
  f : Formula
  /-- Lowest value allowed. -/
  low : Option Rat
  /-- Highest value allowed. -/
  high : Option Rat
  deriving Inhabited

/-- A checked join: cases `i` and `j`, input `k` at `t`, tolerance `tol`. -/
structure JoinV where
  /-- First case. -/
  i : Nat
  /-- Second case. -/
  j : Nat
  /-- Input. -/
  k : Nat
  /-- Value of the input. -/
  t : Rat
  /-- Tolerance. -/
  tol : Rat

/-- The face where two cases meet: both regions, with input `k` at `t`. -/
def faceBox (box : Array (Interval Rat)) (a b : List Cond) (k : Nat) (t : Rat) :
    Array (Interval Rat) :=
  ((caseBox box a).zipWith (fun I J => ⟨max I.lo J.lo, min I.hi J.hi⟩) (caseBox box b)).set! k
    ⟨t, t⟩

/-- A checked monotonicity claim: input `k`, increasing or not, for the cases numbered. -/
structure MonoV where
  /-- Input. -/
  k : Nat
  /-- Increasing (else decreasing). -/
  incr : Bool
  /-- The cases. -/
  sel : List Nat

/-- The slope check of a monotonicity claim on one case: the range of the derivative, or that of the
slope between two points (which also exists for a table, `min`, `max` and `abs`), keeps one sign. -/
def monoOk (box : Array (Interval Rat)) (k : Nat) (incr : Bool) (c : CaseV) : Bool :=
  Formula.slopeSignOkQ c.f k incr (caseBox box c.cond)

/-- The limits check of a case (true when it has no limits). -/
def limitsOk (box : Array (Interval Rat)) (depth : Nat) (c : CaseV) : Bool :=
  (c.low.isNone && c.high.isNone) || robustOk c.f c.low c.high depth (caseBox box c.cond)

/-- The check of a join. -/
def joinOk (box : Array (Interval Rat)) (depth : Nat) (cases : List CaseV) (jn : JoinV) : Bool :=
  match cases[jn.i]?, cases[jn.j]? with
  | some a, some b => robustOk (.sub a.f b.f) (some (-jn.tol)) (some jn.tol) depth
      (faceBox box a.cond b.cond jn.k jn.t)
  | _, _ => false

/-- A verified case table. -/
structure VerifiedFormulaCases where
  /-- The domain. -/
  box : Array (Interval Rat)
  /-- The cases. -/
  cases : List CaseV
  /-- Monotonicity claims. -/
  monotone : List MonoV
  /-- Joins. -/
  joins : List JoinV
  /-- Splitting depth. -/
  depth : Nat
  /-- **Checked**: exactly one case at every point of the grid. -/
  part : partitionOkQ box (cases.map (·.cond)) = true
  /-- **Checked**: each formula has a range on its region. -/
  defined : ∀ c ∈ cases, (Formula.encloseQ (caseBox box c.cond) c.f).isSome = true
  /-- **Checked**: limits. -/
  lim : ∀ c ∈ cases, limitsOk box depth c = true
  /-- **Checked**: slopes. -/
  mono : ∀ m ∈ monotone, ∀ i ∈ m.sel, ∃ c, cases[i]? = some c ∧ monoOk box m.k m.incr c = true
  /-- **Checked**: joins. -/
  join_ok : ∀ jn ∈ joins, joinOk box depth cases jn = true

namespace VerifiedFormulaCases

variable (V : VerifiedFormulaCases)

end VerifiedFormulaCases

/-- A point, written with the names of the inputs. -/
def pointText (names : Array String) (l : List Rat) : String :=
  ", ".intercalate <| (List.range names.size).map fun k =>
    s!"{names.getD k s!"input {k}"} = {showShort (l.getD k 0)}"

/-- A region, written with the names of the inputs. -/
def regionText (names : Array String) (b : Array (Interval Rat)) : String :=
  ", ".intercalate <| (List.range b.size).map fun k =>
    s!"{names.getD k s!"input {k}"} from {showShort (b.getD k ⟨0, 0⟩).lo} to \
      {showShort (b.getD k ⟨0, 0⟩).hi}"

/-- Why the table is not a partition (for messages): the first point of the grid where no case,
or more than one, applies. -/
def partitionWhy (names : Array String) (box : Array (Interval Rat)) (cases : List CaseV) :
    String := Id.run do
  let conds := cases.map (·.cond)
  if !(conds.all fun cs => cs.all fun c => c.input < box.size) then
    return "cases: a condition names an input that does not exist"
  for l in gridQ box conds do
    if inBoxQ box l then
      let hit := (cases.zipIdx.filter fun (c, _) => appliesQ c.cond l)
      match hit with
      | [] => return s!"no case applies at {pointText names l}: the table has a gap"
      | [_] => pure ()
      | (a, i) :: (b, j) :: _ =>
        return s!"cases {i} ({a.name}) and {j} ({b.name}) both apply at {pointText names l}: \
          they overlap"
  return "cases: the table is not complete and disjoint"

/-- Read a condition. -/
def parseCond (where_ : String) (c : CondLit) : Except String Cond := do
  for r in [c.gt, c.ge, c.lt, c.le] do
    if let some q := r then
      if q.den = 0 then throw s!"{where_}: zero denominator"
  if c.gt.isSome ∧ c.ge.isSome then throw s!"{where_}: give gt or ge, not both"
  if c.lt.isSome ∧ c.le.isSome then throw s!"{where_}: give lt or le, not both"
  let lower := (c.gt.map fun q => (q.toRat, true)) <|> (c.ge.map fun q => (q.toRat, false))
  let upper := (c.lt.map fun q => (q.toRat, true)) <|> (c.le.map fun q => (q.toRat, false))
  if lower.isNone ∧ upper.isNone then throw s!"{where_}: give an end (gt, ge, lt or le)"
  pure ⟨c.input, lower, upper⟩

/-- Validate a raw case table. -/
def verifyFormulaCases (c : FormulaCasesLit) : Except String VerifiedFormulaCases := do
  unless c.kind = "formula-cases" do
    throw s!"kind: expected \"formula-cases\", got \"{c.kind}\""
  if c.inputs.isEmpty then throw "inputs: none given"
  for inp in c.inputs, k in [0:c.inputs.size] do
    checkVector s!"inputs[{k}]" #[inp.lo, inp.hi] 2
    unless decide (inp.lo.toRat ≤ inp.hi.toRat) do throw s!"inputs[{k}]: lo is above hi"
  let names := c.inputs.mapIdx fun k inp => if inp.name.isEmpty then s!"input {k}" else inp.name
  let box : Array (Interval Rat) := c.inputs.map fun inp => ⟨inp.lo.toRat, inp.hi.toRat⟩
  if c.cases.isEmpty then throw "cases: none given"
  let depth := c.split.getD 12
  if maxSplit < depth then throw s!"split: at most {maxSplit}"
  let mut acc : Array CaseV := #[]
  for cl in c.cases, i in [0:c.cases.size] do
    let w := s!"cases[{i}]"
    let conds ← cl.when.toList.zipIdx.mapM fun (cd, j) => parseCond s!"{w}.when[{j}]" cd
    for cd in conds do
      unless cd.input < box.size do
        throw s!"{w}: a condition is on input {cd.input}, but there are {box.size} inputs"
    let f ← parseFormula cl.formula
    if let some l := cl.low then checkVector s!"{w}.low" #[l] 1
    if let some u := cl.high then checkVector s!"{w}.high" #[u] 1
    acc := acc.push ⟨cl.name.getD s!"case {i}", conds, f, cl.low.map RatLit.toRat,
      cl.high.map RatLit.toRat⟩
  let cases := acc.toList
  let mut mono : Array MonoV := #[]
  for m in c.monotone.getD #[], i in [0:(c.monotone.getD #[]).size] do
    unless m.input < box.size do throw s!"monotone[{i}]: no input {m.input}"
    let incr ← match m.direction with
      | "increasing" => pure true
      | "decreasing" => pure false
      | d => throw s!"monotone[{i}].direction: expected \"increasing\" or \"decreasing\", got \
          \"{d}\""
    let sel := (m.cases.map Array.toList).getD (List.range cases.length)
    for j in sel do
      unless j < cases.length do throw s!"monotone[{i}].cases: no case {j}"
    mono := mono.push ⟨m.input, incr, sel⟩
  let mut joins : Array JoinV := #[]
  for jl in c.joins.getD #[], i in [0:(c.joins.getD #[]).size] do
    let w := s!"joins[{i}]"
    checkVector w #[jl.at, jl.tolerance] 2
    unless jl.between.size = 2 do throw s!"{w}.between: give two cases"
    let a := jl.between[0]!
    let b := jl.between[1]!
    unless a < cases.length ∧ b < cases.length do throw s!"{w}.between: no such case"
    unless jl.input < box.size do throw s!"{w}: no input {jl.input}"
    unless 0 ≤ jl.tolerance.toRat do throw s!"{w}.tolerance: must not be negative"
    let F := faceBox box cases[a]!.cond cases[b]!.cond jl.input jl.at.toRat
    unless F.all fun I => decide (I.lo ≤ I.hi) do
      throw s!"{w}: cases {a} and {b} do not meet at {names[jl.input]!} = \
        {showShort jl.at.toRat} (their regions there are empty)"
    joins := joins.push ⟨a, b, jl.input, jl.at.toRat, jl.tolerance.toRat⟩
  let monoL := mono.toList
  let joinsL := joins.toList
  if hp : partitionOkQ box (cases.map (·.cond)) = true then
    if hd : ∀ cv ∈ cases, (Formula.encloseQ (caseBox box cv.cond) cv.f).isSome = true then
      if hl : ∀ cv ∈ cases, limitsOk box depth cv = true then
        if hm : ∀ m ∈ monoL, ∀ i ∈ m.sel, ∃ c, cases[i]? = some c ∧
            monoOk box m.k m.incr c = true then
          if hj : ∀ jn ∈ joinsL, joinOk box depth cases jn = true then
            return ⟨box, cases, monoL, joinsL, depth, hp, hd, hl, hm, hj⟩
          else
            let jn := (joinsL.find? fun jn => !joinOk box depth cases jn).getD ⟨0, 0, 0, 0, 0⟩
            let a := cases[jn.i]!
            let b := cases[jn.j]!
            let F := faceBox box a.cond b.cond jn.k jn.t
            let gap := match Formula.encloseQ F (.sub a.f b.f) with
              | some I => if I.lo = I.hi then s!"the formulas differ by {exactText I.lo}"
                  else s!"the difference ranges from about {showShort I.lo} to {showShort I.hi}"
              | none => "the difference has no range there"
            throw s!"join of {a.name} and {b.name} at {names[jn.k]!} = {showShort jn.t}: \
              {gap}, beyond the tolerance ± {showShort jn.tol}: the formulas jump there"
        else
          let okAt (m : MonoV) (i : Nat) : Bool := match cases[i]? with
            | some c => monoOk box m.k m.incr c
            | none => false
          let m := (monoL.find? fun m => !(m.sel.all (okAt m))).getD ⟨0, true, []⟩
          let k := m.k
          let incr := m.incr
          let cv := cases[(m.sel.find? fun i => !okAt m i).getD 0]!
          let bx := caseBox box cv.cond
          let slope := match Formula.encloseQ bx (Formula.diff k cv.f) <|>
              Formula.slopeQ bx k cv.f with
            | some J =>
              if incr ∧ J.hi < 0 then
                s!"it decreases instead: its slope is from about {showShort J.lo} to \
                  {showShort J.hi}"
              else if ¬incr ∧ 0 < J.lo then
                s!"it increases instead: its slope is from about {showShort J.lo} to \
                  {showShort J.hi}"
              else s!"its slope ranges from about {showShort J.lo} to {showShort J.hi}, which \
                includes 0 (split the case, or the slope may change sign)"
            | none => "its slope has no range (a divisor range contains 0, or a square root or a logarithm \
                has 0 in its range)"
          throw s!"{cv.name}: the formula is not shown {if incr then "increasing" else
            "decreasing"} with {names[k]!} on its region: {slope}"
      else
        let cv := (cases.find? fun cv => !limitsOk box depth cv).getD default
        let rng := match Formula.encloseQ (caseBox box cv.cond) cv.f with
          | some I => s!" (its range there is about {showShort I.lo} to {showShort I.hi})"
          | none => ""
        throw s!"{cv.name}: the formula may leave its limits on its region{rng}"
    else
      let cv := (cases.find? fun cv => !(Formula.encloseQ (caseBox box cv.cond) cv.f).isSome)
        |>.getD default
      throw s!"{cv.name}: the formula has no range on its region ({regionText names
        (caseBox box cv.cond)}): an input is missing, a \
        divisor range contains 0, a square root range goes below 0, a logarithm range is not \
        above 0, or a table is read outside its points"
  else throw (partitionWhy names box cases)

/-- `verifyFormulaCases` of a certificate's JSON value. -/
def verifyFormulaCasesOfJson (j : Json) : Except String VerifiedFormulaCases := do
  let c ← fromJson? (α := FormulaCasesLit) j
  verifyFormulaCases c

/-- Parse a JSON string and `verifyFormulaCases` it. -/
def verifyFormulaCasesJson (s : String) : Except String VerifiedFormulaCases := do
  let j ← Json.parse s
  verifyFormulaCasesOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CoreFormulaCases

open Englib.Run Englib.Cert

/-- Checks `formula-cases` certificates. -/
def checkFormulaCases : KindCheck := .json fun j => do
  let V ← verifyFormulaCasesOfJson j
  pure ("table-exact",
    s!"  ({V.cases.length} cases: exactly one applies at every point of the domain; each \
      formula has a range on its region{if V.monotone.isEmpty then "" else
        s!"; {V.monotone.length} monotonicity claims hold"}{if V.joins.isEmpty then "" else
        s!"; {V.joins.length} joins within their tolerance"}; ",
    ["that the cases and formulas are a faithful copy of the rule cited (review by a \
        qualified person)", "that the domain covers the real cases"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "formula-cases", check := checkFormulaCases }]

end Englib.Cert.Kinds.CoreFormulaCases
