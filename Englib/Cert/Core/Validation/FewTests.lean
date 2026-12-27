/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.Dimensional
public import Englib.Core.Validation.FewTests.Defs
public import Englib.Core.Validation.FewTests.Groups.Defs

/-!
# Certificates: a bound over a whole domain from a few tests (JSON)

A `few-tests-validation` certificate holds a few tests of a quantity, an assumed range of slopes
along each input, a domain of use (a box), and a claim on the whole domain: `low ≤ f ≤ high`, or,
for the error of a model, `|predicted − real| ≤ maxError` (`Englib.Core.Validation.FewTests`).

```json
{ "kind": "few-tests-validation",
  "inputs": [ {"name": "load", "units": "kN", "low": 0, "high": 50, "minSlope": 0},
              {"name": "length", "units": "m", "low": 1, "high": 3, "minSlope": 0} ],
  "tests": [ {"at": [50, 3], "measured": 11.8, "uncertainty": 0.4} ],
  "high": 15, "highProof": [0],
  "quantity": "deflection", "units": "mm" }
```

* `minSlope`, `maxSlope`: **the assumption**, the least and the greatest slope of the quantity (for
  a model, of its error) along the input; left out, there is no limit on that side. A rising trend
  is `minSlope` 0. It is assumed on the smallest box that holds the domain and the tests.
* A test: the inputs `at` which it was made; `from` and `to`, the box of the true inputs when they
  are not known exactly (default: `at`); the `measured` value, wrong by at most `uncertainty`; for
  `maxError`, also the `predicted` value, wrong by at most `predictedUncertainty` (default 0).
* `highProof`: the domain cut into cells, in preorder: `[input, value]` cuts a cell, first the part
  below, then the part above; a number is a test, which proves the bound in the cell. `lowProof` is
  the same for the lower bound; `maxError` needs both.
* `groups` (optional): dimensionless groups of the inputs, `{"name", "exponents", "minSlope",
  "maxSlope"}`. The slopes are then those along the groups, and the proofs cut the groups; the
  inputs are positive and `units` are SI units.

## Main definitions

* `Cert.FewTestsLit`, `Cert.VerifiedFewTests`, `Cert.verifyFewTestsJson`.

## Main statements

In `Englib.Cert.Core.Validation.FewTests.Meaning`: `Cert.VerifiedFewTests.le_high`, `low_le`,
`error_le`, `exists_fit`, and the same for groups, `grouped_le_high`, `grouped_low_le`,
`grouped_exists_fit`.

## Tags

certificate, JSON, validation, few tests, model error, trend, slope, domain of use
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

open Englib.FewTests

/-- The most tests of one certificate: every pair is compared, so the work grows with the square
of their number. A limit of this library, for time only. -/
def fewTestsMax : Nat := 1000

/-- One input. -/
structure FewTestsInputLit where
  /-- Its name. -/
  name : String
  /-- Its units (with `groups`: SI units, read by the checker). -/
  units : Option String := none
  /-- The least value in the domain of use. -/
  low : RatLit
  /-- The greatest value in the domain of use. -/
  high : RatLit
  /-- The least slope along this input (left out: no limit). -/
  minSlope : Option RatLit := none
  /-- The greatest slope along this input (left out: no limit). -/
  maxSlope : Option RatLit := none
  deriving FromJson, ToJson

/-- A dimensionless group of the inputs. -/
structure FewTestsGroupLit where
  /-- Its name. -/
  name : String
  /-- The exponent of each input, by name. -/
  exponents : Json
  /-- The least slope along this group (left out: no limit). -/
  minSlope : Option RatLit := none
  /-- The greatest slope along this group (left out: no limit). -/
  maxSlope : Option RatLit := none
  deriving FromJson, ToJson

/-- One test. -/
structure FewTestsTestLit where
  /-- A name (for the report). -/
  name : Option String := none
  /-- The inputs as set. -/
  «at» : Array RatLit
  /-- The least values the inputs may have had (default: `at`). -/
  «from» : Option (Array RatLit) := none
  /-- The greatest values the inputs may have had (default: `at`). -/
  to : Option (Array RatLit) := none
  /-- The measured value. -/
  measured : RatLit
  /-- The measured value is wrong by at most this. -/
  uncertainty : RatLit
  /-- The value the model predicts (with `maxError`). -/
  predicted : Option RatLit := none
  /-- The predicted value is wrong by at most this (default 0). -/
  predictedUncertainty : Option RatLit := none
  deriving FromJson, ToJson

/-- Raw (untrusted) `few-tests-validation` certificate. -/
structure FewTestsLit where
  /-- Must be `"few-tests-validation"`. -/
  kind : String
  /-- The inputs, with the domain of use and the slopes. -/
  inputs : Array FewTestsInputLit
  /-- Dimensionless groups of the inputs, with the slopes along them. -/
  groups : Option (Array FewTestsGroupLit) := none
  /-- The tests. -/
  tests : Array FewTestsTestLit
  /-- The claim: the quantity is at least this. -/
  low : Option RatLit := none
  /-- The claim: the quantity is at most this. -/
  high : Option RatLit := none
  /-- The claim: the predicted value is within this of the real one. -/
  maxError : Option RatLit := none
  /-- The cells that prove the lower bound, in preorder. -/
  lowProof : Option (Array Json) := none
  /-- The cells that prove the upper bound, in preorder. -/
  highProof : Option (Array Json) := none
  /-- What is measured (for the report). -/
  quantity : Option String := none
  /-- Its units (for the report). -/
  units : Option String := none
  deriving FromJson, ToJson

/-- What a test reads: two values and how wrong each may be. -/
structure FewTestsReading where
  /-- The measured value. -/
  measured : Rat
  /-- Its greatest error. -/
  uncertainty : Rat
  /-- The predicted value (`none` when the claim is about the quantity itself). -/
  predicted : Option Rat
  /-- Its greatest error. -/
  predictedUncertainty : Rat
  deriving Inhabited

/-- The least value of the bounded quantity that the reading allows: the measured value less its
uncertainty; for a model, the predicted value less the measured one, less both uncertainties. -/
def FewTestsReading.lo (r : FewTestsReading) : Rat :=
  match r.predicted with
  | none => r.measured - r.uncertainty
  | some p => p - r.measured - (r.uncertainty + r.predictedUncertainty)

/-- The greatest value of the bounded quantity that the reading allows. -/
def FewTestsReading.hi (r : FewTestsReading) : Rat :=
  match r.predicted with
  | none => r.measured + r.uncertainty
  | some p => p - r.measured + (r.uncertainty + r.predictedUncertainty)

/-- The intervals of the tests are those of the readings, all of one sort. -/
def readingsOk (P : Problem) (model : Bool) (rs : Array FewTestsReading) : Bool :=
  decide (P.tests.size = rs.size) && (List.range P.tests.size).all fun i =>
    let t := P.tests.getD i default
    let r := rs.getD i default
    decide (t.lo = r.lo) && decide (t.hi = r.hi) && decide (r.predicted.isSome = model)

/-- For a model, the claim is `-E ≤ error ≤ E`. -/
def errorClaimOk (P : Problem) : Option Rat → Bool
  | none => true
  | some E => decide (P.low.map (·.1) = some (-E)) && decide (P.high.map (·.1) = some E)

/-- A verified `few-tests-validation` certificate. -/
structure VerifiedFewTests where
  /-- The assumption, the domain, the tests, the claim and its evidence. -/
  P : Problem
  /-- The dimensionless groups, if the inputs of `P` are groups. -/
  G : Option Grouped
  /-- What each test reads. -/
  readings : Array FewTestsReading
  /-- The claim on the error of a model, if it is one. -/
  maxError : Option Rat
  /-- **Proof** of the check. -/
  ok : P.check = true
  /-- **Proof**: the groups hold the domain and the tests. -/
  grouped : G.all (·.check P) = true
  /-- **Proof**: the intervals of the tests are those of the readings. -/
  read : readingsOk P maxError.isSome readings = true
  /-- **Proof**: the claim is that on the error. -/
  claim : errorClaimOk P maxError = true

/-! ### Reading -/

/-- The cells of one side, from their preorder list, read from its end. -/
def readCover (what : String) (n tests : Nat) (nodes : Array Json) : Except String Cover := do
  let mut stack : List Cover := []
  for r in [0:nodes.size] do
    let i := nodes.size - 1 - r
    let w := s!"{what}[{i}]"
    match nodes.getD i .null with
    | .arr a =>
      let (j, v) ← match a.toList with
        | [j, v] => do
          let j ← (fromJson? (α := Nat) j).mapError (s!"{w}: " ++ ·)
          let v ← (fromJson? (α := RatLit) v).mapError (s!"{w}: " ++ ·)
          pure (j, v)
        | _ => throw s!"{w}: a cut is [input, value]"
      unless j < n do throw s!"{w}: a cut names number {j}, of 0 to {n - 1}"
      checkVector w #[v] 1
      match stack with
      | p :: q :: rest => stack := .cut j v.toRat p q :: rest
      | _ => throw s!"{w}: a cut must be followed by its two parts"
    | j =>
      let k ← (fromJson? (α := Nat) j).mapError fun _ =>
        s!"{w}: give a cut [input, value] or the number of a test"
      unless k < tests do throw s!"{w}: test {k}, of 0 to {tests - 1}"
      stack := .test k :: stack
  match stack with
  | [p] => pure p
  | [] => throw s!"{what}: empty"
  | _ => throw s!"{what}: cells after the end"

/-- The slopes allowed along one input or group. -/
def readSlope (what : String) (a b : Option RatLit) : Except String Slope := do
  if let some a := a then checkVector s!"{what}.minSlope" #[a] 1
  if let some b := b then checkVector s!"{what}.maxSlope" #[b] 1
  let s : Slope := ⟨a.map RatLit.toRat, b.map RatLit.toRat⟩
  unless s.ok do throw s!"{what}: maxSlope is below minSlope, no slope is allowed"
  pure s

/-- What a test reads. -/
def readReading (what : String) (model : Bool) (t : FewTestsTestLit) :
    Except String FewTestsReading := do
  let pu := t.predictedUncertainty.getD ⟨0, 1⟩
  checkVector what (#[t.measured, t.uncertainty, pu] ++ t.predicted.toArray)
    (3 + t.predicted.toArray.size)
  if t.uncertainty.toRat < 0 then throw s!"{what}.uncertainty: at least 0"
  if pu.toRat < 0 then throw s!"{what}.predictedUncertainty: at least 0"
  if model && t.predicted.isNone then
    throw s!"{what}.predicted: maxError needs the value that the model predicts for each test"
  if !model && (t.predicted.isSome || t.predictedUncertainty.isSome) then
    throw s!"{what}.predicted: it goes with maxError"
  pure ⟨t.measured.toRat, t.uncertainty.toRat, t.predicted.map RatLit.toRat, pu.toRat⟩

/-- The smallest box that holds two boxes. -/
def hullBox (A B : Box) : Box :=
  A.zipWith (fun a b => (min a.1 b.1, max a.2 b.2)) B

/-! ### Messages -/

/-- The first cell where a proof fails: the cell and the number of its test. -/
def Cover.fails (s : Array Slope) (n : Nat) (ts : Array Test) (H : Rat) :
    Cover → Box → Option (Box × Nat)
  | .test i, C => if leafOk s n (ts.getD i default) C H then none else some (C, i)
  | .cut j v p q, C =>
    let c := C.getD j (0, 0)
    (Cover.fails s n ts H p (C.set! j (c.1, v))).orElse fun _ =>
      Cover.fails s n ts H q (C.set! j (v, c.2))

/-- A cell in words. -/
def cellText (names : Array String) (C : Box) : String :=
  ", ".intercalate ((C.zip names).toList.map fun (r, nm) =>
    s!"{nm} from {showShort r.1} to {showShort r.2}")

/-- A test in words. -/
def testText (c : FewTestsLit) (i : Nat) : String :=
  match (c.tests[i]?).bind (·.name) with
  | some nm => s!"test {i} ({nm})"
  | none => s!"test {i}"

/-- Why one side is not proved. `sign` is `-1` for the lower bound, seen for `-f`. -/
def sideWhy (c : FewTestsLit) (names : Array String) (s : Array Slope) (n : Nat) (ts : Array Test)
    (H : Rat) (p : Cover) (dom : Box) (sign : Rat) : String :=
  let side := if sign < 0 then "low" else "high"
  match Cover.fails s n ts H p dom with
  | none => s!"{side}Proof: the check failed"
  | some (C, i) =>
    let t := ts.getD i default
    let got := match costIn s t.range C n with
      | none => "no bound at all (a slope without limit points away from it)"
      | some r => s!"only {if sign < 0 then "at least" else "at most"} \
          {showShort (sign * (t.hi + r))}"
    notProved s!"{side}Proof: in the cell {cellText names C}, {testText c i} gives {got}, and the \
      claim is {if sign < 0 then "at least" else "at most"} {showShort (sign * H)}: another test, \
      smaller cells or a new test there may prove it"

/-- The first two tests that contradict the assumed slopes. -/
def agreeWhy (c : FewTestsLit) (P : Problem) : String := Id.run do
  for t in P.tests, i in [0:P.tests.size] do
    for u in P.tests, k in [0:P.tests.size] do
      unless pairOk P.slopes P.n t u do
        let most := (cost P.slopes t.at_ u.at_ P.n).getD 0
        let maybe := match costIn P.slopes t.range u.range P.n with
          | some r => decide (u.lo ≤ t.hi + r)
          | none => true
        let what := if c.maxError.isSome then "the error" else "the quantity"
        let why := s!"from {testText c i} to {testText c k}, {what} goes from at most \
          {showShort t.hi} to at least {showShort u.lo}, but the assumed slopes allow a change of \
          at most {showShort most}"
        if i = k then return s!"tests[{i}]: its interval is empty"
        return if maybe then s!"tests: {why} at the inputs in `at`; the tests may still agree at \
            other inputs between `from` and `to`: give those in `at`"
          else s!"tests: they contradict the assumption: {why}. The slopes are wrong, or a test is"
  return "tests: the check failed"

/-! ### The check -/

/-- The problem in the groups: the groups, the slopes along them, and the boxes of the domain and
of the tests. -/
def readGroups (c : FewTestsLit) (gs : Array FewTestsGroupLit) (dom : Box)
    (points : Array (Array Rat)) (ranges : Array Box) :
    Except String (Grouped × Array Slope × Box × Array (Array Rat) × Array Box) := do
  if c.units.isSome then
    throw "units: with groups, the quantity is dimensionless; leave its units out"
  let mut quantities : Array UcQuantityLit := #[]
  for q in c.inputs, j in [0:c.inputs.size] do
    let w := s!"inputs[{j}]"
    if q.minSlope.isSome || q.maxSlope.isSome then
      throw s!"{w}: with groups, the slopes are those along the groups"
    let some u := q.units | throw s!"{w}.units: groups need the unit of each input"
    quantities := quantities.push ⟨q.name, u⟩
  let S ← daSet #[] #[] quantities (gs.map fun g => ⟨g.name, g.exponents⟩) none
  let sizes ← S.qUnits.mapIdxM fun j u => do
    unless u.1.e == 0 do
      throw s!"inputs[{j}].units: its size involves π; give the input in a unit without π"
    pure u.1.q
  let si (x : Array Rat) : Array Rat := x.zipWith (· * ·) sizes
  let siBox (X : Box) : Box := X.zipWith (fun r q => (r.1 * q, r.2 * q)) sizes
  for i in List.finRange S.P.k do
    unless S.P.intPowB i 1 do
      throw s!"groups[{i.val}].exponents: integers only"
  for X in #[dom] ++ ranges do
    for r in X, j in [0:X.size] do
      unless 0 < r.1 do
        throw s!"inputs[{j}]: with groups, the inputs are positive in the domain and in the tests"
  let slopes ← gs.mapIdxM fun i g => readSlope s!"groups[{i}]" g.minSlope g.maxSlope
  let G : Grouped := ⟨S.P, siBox dom, ranges.map siBox, points.map si⟩
  let value (x : Array Rat) : Array Rat :=
    ((List.finRange S.P.k).map fun i => S.P.powVal i 1 fun q => x.getD q.val 0).toArray
  pure (G, slopes, groupBox S.P G.dom, G.points.map value, G.tests.map (groupBox S.P))

/-- The boxes of the inputs: the domain, the inputs of each test as set, and the box of each. -/
def readPlaces (c : FewTestsLit) :
    Except String (Box × Array (Array Rat) × Array Box) := do
  let n := c.inputs.size
  let mut dom : Box := #[]
  for q in c.inputs, j in [0:n] do
    checkVector s!"inputs[{j}]" #[q.low, q.high] 2
    let (a, b) := (q.low.toRat, q.high.toRat)
    unless a ≤ b do throw s!"inputs[{j}]: high {showShort b} is below low {showShort a}"
    dom := dom.push (a, b)
  let mut points : Array (Array Rat) := #[]
  let mut ranges : Array Box := #[]
  for t in c.tests, i in [0:c.tests.size] do
    let lo := t.from.getD t.at
    let hi := t.to.getD t.at
    checkVector s!"tests[{i}].at" t.at n
    checkVector s!"tests[{i}].from" lo n
    checkVector s!"tests[{i}].to" hi n
    let x := t.at.map RatLit.toRat
    let X := (lo.map RatLit.toRat).zip (hi.map RatLit.toRat)
    for r in X, v in x, j in [0:n] do
      unless r.1 ≤ v && v ≤ r.2 do
        throw s!"tests[{i}].at[{j}]: {showShort v} is not between `from` and `to`"
    points := points.push x
    ranges := ranges.push X
  pure (dom, points, ranges)

/-- One side of the claim, with its proof. -/
def readSide (side : String) (n tests : Nat) (b : Option Rat) (p : Option (Array Json)) :
    Except String (Option (Rat × Cover)) := do
  match b, p with
  | none, none => pure none
  | some b, some p => pure (some (b, ← readCover s!"{side}Proof" n tests p))
  | some _, none => throw s!"{side}Proof: missing; the list of cells that prove the {side} bound"
  | none, some _ => throw s!"{side}Proof: there is no {side} bound to prove"

/-- Validate a raw `few-tests-validation` certificate. -/
def verifyFewTests (c : FewTestsLit) : Except String VerifiedFewTests := do
  unless c.kind = "few-tests-validation" do
    throw s!"kind: expected \"few-tests-validation\", got \"{c.kind}\""
  if c.inputs.isEmpty then throw "inputs: at least one"
  if c.tests.isEmpty then throw "tests: at least one"
  if fewTestsMax < c.tests.size then
    throw s!"tests: at most {fewTestsMax} (every pair is compared)"
  for b in [("low", c.low), ("high", c.high), ("maxError", c.maxError)] do
    if let some x := b.2 then checkVector b.1 #[x] 1
  let E := c.maxError.map RatLit.toRat
  let (low, high) ← match E with
    | some E => do
      if c.low.isSome || c.high.isSome then throw "maxError: give it, or low and high, not both"
      pure (some (-E), some E)
    | none => pure (c.low.map RatLit.toRat, c.high.map RatLit.toRat)
  if low.isNone && high.isNone then throw "low, high, maxError: no claim is given"
  let rs ← c.tests.mapIdxM fun i t => readReading s!"tests[{i}]" E.isSome t
  let (dom, points, ranges) ← readPlaces c
  let (G, slopes, dom, points, ranges) ← match c.groups with
    | none => do
      let slopes ← c.inputs.mapIdxM fun j q => readSlope s!"inputs[{j}]" q.minSlope q.maxSlope
      pure (none, slopes, dom, points, ranges)
    | some gs => do
      let (G, r) ← readGroups c gs dom points ranges
      pure (some G, r)
  let n := slopes.size
  let names := match c.groups with
    | none => c.inputs.map (·.name)
    | some gs => gs.map (·.name)
  let mut tests : Array Test := #[]
  for r in rs, x in points, X in ranges do
    tests := tests.push ⟨x, X, r.lo, r.hi⟩
  let P : Problem := {
    n := n, slopes := slopes, dom := dom
    region := ranges.foldl hullBox dom
    tests := tests
    low := ← readSide "low" n tests.size low c.lowProof
    high := ← readSide "high" n tests.size high c.highProof }
  if h : P.check = true then
    if hG : G.all (·.check P) = true then
      if hr : readingsOk P E.isSome rs = true then
        if hE : errorClaimOk P E = true then return ⟨P, G, rs, E, h, hG, hr, hE⟩
        else throw "internal: claim"
      else throw "internal: readings"
    else throw "internal: groups"
  else
    unless P.agree do throw (agreeWhy c P)
    if let some (H, p) := P.high then
      unless P.highOk do
        throw (sideWhy c names P.slopes n P.tests H p dom 1)
    if let some (L, p) := P.low then
      unless P.lowOk do
        throw (sideWhy c names (P.slopes.map Slope.neg) n (P.tests.map Test.neg) (-L) p dom (-1))
    throw "internal: the check failed"

/-- Refuse the fields that the entries of the list `key` do not have: a misspelt `from` or
`predictedUncertainty` left aside would make a test say more than it does. -/
def onlyFields (j : Json) (key : String) (known : List String) : Except String Unit := do
  if let some a := ((j.getObjVal? key).toOption.bind (·.getArr?.toOption)) then
    for x in a, i in [0:a.size] do
      if let some kv := x.getObj?.toOption then
        for (k, _) in kv.toList do
          unless known.contains k do
            throw s!"{key}[{i}]: unknown field \"{k}\" (known: {", ".intercalate known})"

/-- Read a raw certificate, with only known fields in its lists. -/
def readFewTests (j : Json) : Except String FewTestsLit := do
  onlyFields j "inputs" ["name", "units", "low", "high", "minSlope", "maxSlope"]
  onlyFields j "groups" ["name", "exponents", "minSlope", "maxSlope"]
  onlyFields j "tests" ["name", "at", "from", "to", "measured", "uncertainty", "predicted",
    "predictedUncertainty"]
  fromJson? (α := FewTestsLit) j

/-- `verifyFewTests` of a certificate's JSON value. -/
def verifyFewTestsOfJson (j : Json) : Except String VerifiedFewTests := do
  let cert ← readFewTests j
  verifyFewTests cert

/-- Parse a JSON string and `verifyFewTests` it. -/
def verifyFewTestsJson (s : String) : Except String VerifiedFewTests := do
  let j ← Json.parse s
  verifyFewTestsOfJson j

/-- The number of cells of a proof. -/
def Cover.cells : Cover → Nat
  | .test _ => 1
  | .cut _ _ p q => Cover.cells p + Cover.cells q

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CoreValidationFewTests

open Englib.Run Englib.Cert Englib.FewTests

/-- The assumed slopes in words. -/
def slopeText (name : String) (s : Slope) : String :=
  match s.lo, s.hi with
  | none, none => s!"any slope along {name}"
  | some a, none => if a = 0 then s!"never falls when {name} rises" else
      s!"slope at least {showShort a} along {name}"
  | none, some b => if b = 0 then s!"never rises when {name} rises" else
      s!"slope at most {showShort b} along {name}"
  | some a, some b => s!"slope from {showShort a} to {showShort b} along {name}"

/-- Checks `few-tests-validation` certificates. -/
def checkFewTests : KindCheck := .json fun j => do
  let c ← readFewTests j
  let V ← verifyFewTests c
  let names := match c.groups with
    | none => c.inputs.map (·.name)
    | some gs => gs.map (·.name)
  let u := match c.units with
    | some u => " " ++ u
    | none => ""
  let cells := (V.P.low.map fun p => Cover.cells p.2).getD 0 +
    (V.P.high.map fun p => Cover.cells p.2).getD 0
  let claim := match V.maxError, V.P.low.map (·.1), V.P.high.map (·.1) with
    | some E, _, _ => s!"|predicted − real| ≤ {showShort E}{u}"
    | _, some l, some h => s!"from {showShort l} to {showShort h}{u}"
    | _, some l, none => s!"at least {showShort l}{u}"
    | _, none, some h => s!"at most {showShort h}{u}"
    | _, none, none => ""
  let what := match c.quantity, V.maxError with
    | some q, none => q
    | some q, some _ => s!"the error of the predicted {q}"
    | none, none => "the quantity"
    | none, some _ => "the error of the model"
  let slopes := "; ".intercalate ((V.P.slopes.zip names).toList.map fun (s, nm) => slopeText nm s)
  let wider := if V.P.region == V.P.dom then "" else
    s!", assumed also outside the domain, as far as the tests: {cellText names V.P.region}"
  let plural (n : Nat) (s : String) := s!"{n} {s}{if n = 1 then "" else "s"}"
  pure ("proved",
    s!"  ({what}: {claim} on the whole domain, from {plural V.P.tests.size "test"}, \
      {plural cells "cell"}; ",
    [s!"ASSUMED, and not shown by the tests: {what} has these slopes: {slopes}{wider}",
      "each true value is within its uncertainty of the value given, with no exception (not at \
        some confidence), at the inputs given",
      s!"the domain is {cellText (c.inputs.map (·.name)) (c.inputs.map fun q =>
        (q.low.toRat, q.high.toRat))}: nothing is claimed outside it"] ++
    (if V.G.isSome then ["the quantity depends on the inputs only through the groups (true if the \
      inputs listed are all that matter)"] else []) ++
    (if V.maxError.isSome then ["the predicted values are those of the model in use, unchanged \
      since the tests, and the tests were not used to tune it"] else []))

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "few-tests-validation", check := checkFewTests,
    help := "  kind = few-tests-validation: a quantity, or the error of a model, stays within\n" ++
      "    bounds on a whole box of inputs, from a few tests and assumed trends or greatest\n" ++
      "    slopes\n" }]

end Englib.Cert.Kinds.CoreValidationFewTests
