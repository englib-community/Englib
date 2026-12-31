/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Validation.Prediction.Defs
public import Englib.Cert.Fields
public import Englib.Cert.Core.FiniteElement.TriError
public import Englib.Cert.Core.Validation.FewTests

/-!
# Prediction certificates (JSON)

A `prediction` certificate holds everything behind one number computed by a simulation: how wrong
the program may be, how far the inputs may be from the values used, and how wrong the model itself
may be. It claims that the *real* quantity is within its limits for all inputs in their ranges.

```json
{ "kind": "prediction", "quantity": "average temperature rise", "units": "K",
  "inputs": [ { "name": "power", "role": "load", "reference": 1, "low": 0.8, "high": 1.1 },
              { "name": "conductivity", "role": "coefficient",
                "reference": 1, "low": 0.95, "high": 1.05 } ],
  "numerical": { "kind": "tri-error", "goal": { }, "...": "..." },
  "modelForm": { "kind": "few-tests-validation", "maxError": 2, "...": "..." },
  "high": 60 }
```

The two parts are complete certificates, checked here again. The bounds are read from the checked
parts: a certificate cannot quote a smaller error than the one proved. The values that the tests
compare with (`predicted`) are checked too: they must be those of this same model.

## Main definitions

* `Cert.PredictionLit`, `Cert.VerifiedPrediction`, `Cert.verifyPredictionJson`.

## Main statements

* `Cert.VerifiedPrediction.within` (in `Englib.Cert.Core.Validation.Prediction.Meaning`).

## Tags

certificate, JSON, prediction, validation, verification, uncertainty
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

open Englib.FewTests Englib.Prediction

/-- One input (raw). -/
structure PredictionInputLit where
  /-- Its name, that of the same input of `modelForm`. -/
  name : String
  /-- `"load"` or `"coefficient"`. -/
  role : String
  /-- Its value in the numerical problem. -/
  reference : RatLit
  /-- The least value in use. -/
  low : RatLit
  /-- The greatest value in use. -/
  high : RatLit
  /-- Its units (for the report). -/
  units : Option String := none
  deriving FromJson

/-- Raw (untrusted) certificate. -/
structure PredictionLit where
  /-- Must be `"prediction"`. -/
  kind : String
  /-- What is predicted (for the report). -/
  quantity : Option String := none
  /-- Its units (for the report). -/
  units : Option String := none
  /-- The inputs, in the order of those of `modelForm`. -/
  inputs : Array PredictionInputLit
  /-- A `tri-error` certificate with a `goal`. -/
  numerical : Json
  /-- The quantity predicted is this times the `goal` (default 1). -/
  scale : Option RatLit := none
  /-- A `few-tests-validation` certificate with `maxError`. -/
  modelForm : Json
  /-- The real quantity must be at least this. -/
  low : Option RatLit := none
  /-- The real quantity must be at most this. -/
  high : Option RatLit := none
  deriving FromJson

/-- The range of input `j` of a box of the tests. -/
def boxAt (n : Nat) (B : FewTests.Box) (j : Fin n) : Rat × Rat := B.getD j (0, 0)

/-- The problem scales with its load and its coefficient (`HyperTri.Mesh.Scales`). -/
def scalesB (M : HyperTri.Mesh) : Bool :=
  Poly2.isZero M.g && (List.range M.n).all fun k =>
    decide (M.c k = 0) && decide (M.fx k = []) && decide (M.fy k = [])

/-- The value predicted for test `i` is that of this model, for all inputs the test may have had. -/
def testOfModel (T : VerifiedFewTests) (I : Fin T.P.n → Input) (s : Rat) (q : Rat × Rat)
    (i : Nat) : Bool :=
  let B := boxAt T.P.n (T.P.tests.getD i default).range
  let r := T.readings.getD i default
  let m := modelIn I s q B
  boxOk I B && r.predicted.all fun p =>
    decide (p - r.predictedUncertainty ≤ m.1) && decide (m.2 ≤ p + r.predictedUncertainty)

/-- The domain of the tests holds the ranges of use. -/
def coversUse (T : VerifiedFewTests) (B : Fin T.P.n → Rat × Rat) : Bool :=
  (List.finRange T.P.n).all fun j =>
    decide ((boxAt T.P.n T.P.dom j).1 ≤ (B j).1) && decide ((B j).2 ≤ (boxAt T.P.n T.P.dom j).2)

/-- A verified prediction. -/
structure VerifiedPrediction where
  /-- The numerical part: a range for the exact answer of the equations. -/
  G : VerifiedTriGoal
  /-- The model-form part: a bound on the error of the model over a domain. -/
  T : VerifiedFewTests
  /-- The inputs. -/
  I : Fin T.P.n → Input
  /-- Their ranges in use. -/
  use : Fin T.P.n → Rat × Rat
  /-- The quantity predicted is this times the goal. -/
  scale : Rat
  /-- The greatest error of the model. -/
  E : Rat
  /-- The real quantity is at least this. -/
  low : Option Rat
  /-- The real quantity is at most this. -/
  high : Option Rat
  /-- **Proof**: the numerical problem scales. -/
  scales : scalesB G.V.M = true
  /-- **Proof**: `E` is the bound that the tests prove. -/
  hE : T.maxError = some E
  /-- **Proof**: the ranges are in order and above 0. -/
  box : boxOk I use = true
  /-- **Proof**: the domain of the tests holds the ranges of use. -/
  covers : coversUse T use = true
  /-- **Proof**: the tests were compared with this model. -/
  tests : (List.range T.P.tests.size).all (testOfModel T I scale (G.lo, G.hi)) = true
  /-- **Proof**: the range of the model, widened by `E`, is within the limits. -/
  ok : meets (modelIn I scale (G.lo, G.hi) use) E low high = true

/-- The range of the exact model over the ranges of the inputs. -/
def VerifiedPrediction.model (V : VerifiedPrediction) : Rat × Rat :=
  modelIn V.I V.scale (V.G.lo, V.G.hi) V.use

/-- The width added by each part, for the report: the numerical error, the inputs, the model. -/
def predictionShares (q m : Rat × Rat) (e : Rat) : List (String × Rat) :=
  let num := q.2 - q.1
  [("the numerical error", num), ("the ranges of the inputs", m.2 - m.1 - num),
    ("the model itself", 2 * e)]

/-- What to do about the widest part. -/
def predictionFix (q m : Rat × Rat) (e : Rat) : String :=
  let num := q.2 - q.1
  let inp := m.2 - m.1 - num
  if num ≥ inp ∧ num ≥ 2 * e then "refine the mesh: the numerical error takes the most room"
  else if inp ≥ 2 * e then "narrow the ranges of the inputs: they take the most room"
  else "more or better tests, or a better model: the error of the model takes the most room"

/-- Refuse a part with a field that its kind does not have: the driver looks only at the fields of
the whole certificate. -/
def onlyPartFields (what kind : String) (j : Json) : Except String Unit := do
  let known := (knownFields.lookup kind).getD []
  if let some kv := j.getObj?.toOption then
    for (k, _) in kv.toList do
      unless known.contains k do throw s!"{what}: unknown field \"{k}\""

/-- Read a raw certificate, with only known fields in its inputs and its parts. -/
def readPrediction (j : Json) : Except String PredictionLit := do
  onlyFields j "inputs" ["name", "role", "reference", "low", "high", "units"]
  let c ← fromJson? (α := PredictionLit) j
  onlyPartFields "numerical" "tri-error" c.numerical
  onlyPartFields "modelForm" "few-tests-validation" c.modelForm
  pure c

/-- Validate a raw `prediction` certificate. -/
def verifyPrediction (c : PredictionLit) : Except String VerifiedPrediction := do
  unless c.kind = "prediction" do throw s!"kind: expected \"prediction\", got \"{c.kind}\""
  if c.low.isNone && c.high.isNone then throw "low, high: give at least one limit"
  for x in c.inputs do checkVector s!"input {x.name}" #[x.reference, x.low, x.high] 3
  for l in [c.scale, c.low, c.high] do
    if let some l := l then checkVector "scale, low, high" #[l] 1
  -- the model-form part, with cheap checks before the numerical part
  let t ← (readFewTests c.modelForm).mapError (s!"modelForm: {·}")
  let T ← (verifyFewTests t).mapError (s!"modelForm: {·}")
  match hE : T.maxError with
  | none => throw "modelForm: needs maxError (a bound on the error of the model)"
  | some E =>
  if T.G.isSome then throw "modelForm: dimensionless groups are not taken here"
  let names := t.inputs.map (·.name)
  unless c.inputs.map (·.name) == names do
    throw s!"inputs: must be those of modelForm, in the same order: {", ".intercalate names.toList}"
  let mut ins : Array Input := #[]
  for x in c.inputs do
    let role ← match x.role with
      | "load" => pure Role.load
      | "coefficient" => pure Role.coefficient
      | r => throw s!"input {x.name}: role: expected \"load\" or \"coefficient\", got \"{r}\""
    let (r, a, b) := (x.reference.toRat, x.low.toRat, x.high.toRat)
    unless decide (0 < r) && decide (0 < a) do
      throw s!"input {x.name}: reference and low must be above 0"
    unless decide (a ≤ b) do throw s!"input {x.name}: low is above high"
    ins := ins.push ⟨role, r⟩
  let I : Fin T.P.n → Input := fun j => ins.getD j default
  let uses := c.inputs.map fun x => (x.low.toRat, x.high.toRat)
  let use : Fin T.P.n → Rat × Rat := fun j => uses.getD j (0, 0)
  for x in c.inputs, d in T.P.dom do
    unless decide (d.1 ≤ x.low.toRat) && decide (x.high.toRat ≤ d.2) do
      throw s!"input {x.name}: used from {showShort x.low.toRat} to {showShort x.high.toRat}, but \
        the error of the model is known only from {showShort d.1} to {showShort d.2}"
  -- the numerical part
  let e ← (fromJson? (α := TriErrorLit) c.numerical).mapError (s!"numerical: {·}")
  let some G ← (verifyTriGoal e).mapError (s!"numerical: {·}")
    | throw "numerical: needs a goal (the quantity predicted)"
  unless scalesB G.V.M do
    throw "numerical: the answer must scale with the load and the coefficient: c = 0 and g = 0"
  let s := (c.scale.map (·.toRat)).getD 1
  let q := (G.lo, G.hi)
  for i in [0:T.P.tests.size] do
    unless testOfModel T I s q i do
      let tt := T.P.tests.getD i default
      let m := modelIn I s q (boxAt T.P.n tt.range)
      let r := T.readings.getD i default
      let u := max ((r.predicted.getD 0) - m.1) (m.2 - (r.predicted.getD 0))
      throw s!"modelForm: test {i}: the predicted value {showShort (r.predicted.getD 0)} ± \
        {showShort r.predictedUncertainty} is not that of this model, which gives from \
        {showDec m.1 6} to {showDecUp m.2 6} at the inputs of the test (its uncertainty must be \
        at least {showDecUp u 6})"
  let low := c.low.map (·.toRat)
  let high := c.high.map (·.toRat)
  let m := modelIn I s q use
  unless meets m E low high do
    let lim := match low, high with
      | some a, some b => s!"from {showShort a} to {showShort b}"
      | some a, none => s!"at least {showShort a}"
      | none, some b => s!"at most {showShort b}"
      | none, none => ""
    throw s!"the real quantity may be from {showDec (m.1 - E) 6} to {showDecUp (m.2 + E) 6}; it \
      must be {lim}. Fix: {predictionFix (scaled s q) m E}"
  if h : scalesB G.V.M = true ∧ boxOk I use = true ∧ coversUse T use = true ∧
      (List.range T.P.tests.size).all (testOfModel T I s q) = true ∧
      meets m E low high = true then
    pure ⟨G, T, I, use, s, E, low, high, h.1, hE, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  else throw "prediction: the check does not close (a problem in the checker: please report)"

/-- `verifyPrediction` of a certificate's JSON value. -/
def verifyPredictionOfJson (j : Json) : Except String VerifiedPrediction := do
  let c ← readPrediction j
  verifyPrediction c

/-- Parse a JSON string and `verifyPrediction` it. -/
def verifyPredictionJson (s : String) : Except String VerifiedPrediction := do
  let j ← Json.parse s
  verifyPredictionOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CoreValidationPrediction

open Englib.Run Englib.Cert Englib.Prediction

/-- Checks `prediction` certificates. -/
def checkPrediction : KindCheck := .json fun j => do
  let c ← readPrediction j
  let V ← verifyPrediction c
  let t ← readFewTests c.modelForm
  let u := (c.units.map (" " ++ ·)).getD ""
  let q := scaled V.scale (V.G.lo, V.G.hi)
  let m := V.model
  let range (r : Rat × Rat) := s!"{showDec r.1 4} to {showDecUp r.2 4}{u}"
  let shares := (predictionShares q m V.E).map fun (s, w) => s!"{s} {showDecUp w 4}{u}"
  let slopes := "; ".intercalate ((V.T.P.slopes.zip (t.inputs.map (·.name))).toList.map
    fun (s, nm) => CoreValidationFewTests.slopeText nm s)
  pure ("prediction-within-limits",
    s!"  ({c.quantity.getD "the quantity"}: the exact model gives {range q} at the reference \
      inputs and {range m} over their ranges; reality is within {showShort V.E}{u} of the model, \
      so from {range (m.1 - V.E, m.2 + V.E)}; width added by {", ".intercalate shares}; ",
    ["the mesh, the load and the fixed sides are those of the real part, and the goal is the \
        quantity measured in the tests",
      "the real inputs stay in the ranges given",
      s!"ASSUMED, and not shown by the tests: the error of the model has these slopes: {slopes}",
      "each measured value is within its uncertainty of the real one, at the inputs given",
      "the tests were not used to tune the model"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "prediction", check := checkPrediction }]

end Englib.Cert.Kinds.CoreValidationPrediction
