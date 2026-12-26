/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Core.Statistics.Binomial.Defs
public import Englib.Core.Statistics.Conformal.Defs

/-!
# Statistical claims on test data: error rates and conformal coverage (JSON)

Two certificate kinds about a learned model (or any predictor) judged on data it was not fitted
to.

An `error-rate-bound` certificate: `n` test items with `k` errors, a bound `pᵤ` on the error
rate and a risk `α`. The errors are given as a count (`items`, `errors`) or as the list of
outcomes (`outcomes`, `0` for a correct item and `1` for an error), which the checker counts.
The claim: at most `k` errors in `n` items has probability at most `α` for every error rate
`p ≥ pᵤ`, so `pᵤ` is an upper confidence bound of the error rate at level `1 − α` (at least the
one-sided Clopper–Pearson bound), and `1 − pᵤ` a lower confidence bound of the accuracy.

```json
{ "kind": "error-rate-bound", "outcomes": [0, 0, 1, 0, 0, 0, 0, 0], "bound": 0.5, "risk": 0.05 }
```

A `conformal-coverage` certificate: the scores of the true answers on `n` calibration items, a
miscoverage `α` (`risk`) and a threshold `q`. The checker computes the rank
`k = ⌈(n + 1) (1 − α)⌉` and requires at least `k` calibration scores at or below `q`: `q` is at
least the score of rank `k` from the smallest. The claim: for scores exchangeable with those
of a new item, the new item's true answer has a score at most `q`, so it is in the prediction
set, with probability at least `1 − α` (split conformal prediction, arXiv:2107.07511). With
`tests`, the checker recomputes the prediction set of each test item (the labels whose score is
at most `q`) and counts the items whose given label is in its set.

```json
{ "kind": "conformal-coverage", "scores": [0.1, 0.4, 0.2, 0.3], "risk": 0.25, "threshold": 0.4 }
```

## Main definitions

* `Cert.ErrorRateBoundLit`, `Cert.VerifiedErrorRateBound`, `Cert.verifyErrorRateBoundJson`.
* `Cert.ConformalCoverageLit`, `Cert.VerifiedConformalCoverage`,
  `Cert.verifyConformalCoverageJson`.

## Main statements

In `Englib.Cert.Core.Statistics.Conformal.Meaning`:

* `Cert.VerifiedErrorRateBound.rejects`: **for every error rate `p ≥ pᵤ`, at most `k` errors
  in `n` items has probability at most `α`** (Mathlib's binomial distribution).
* `Cert.VerifiedConformalCoverage.covers`: a score with fewer than `k` calibration scores
  strictly below it is at most the threshold.
* `Cert.VerifiedConformalCoverage.coverage`: **for exchangeable scores, the new score is at
  most the threshold with probability at least `1 − α`**.

## Implementation notes

The error-rate check is one exact sum of `k + 1` terms; the conformal check counts the scores at
or below the threshold in one pass, without sorting (the scores are sorted only to write the
message of a refused certificate). That the test items are independent draws from the
population of use, and that the calibration items are exchangeable with the items met in use,
is evidence, not proved. The conformal guarantee is marginal: over the calibration items and
the new item together.

## Tags

certificate, JSON, error rate, accuracy, confidence bound, Clopper–Pearson, conformal
prediction, coverage, machine learning
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-! ### Error rate bound -/

/-- Raw (untrusted) `error-rate-bound` certificate. -/
structure ErrorRateBoundLit where
  /-- Must be `"error-rate-bound"`. -/
  kind : String
  /-- Number of test items `n` (required without `outcomes`). -/
  items : Option Nat := none
  /-- Number of errors `k` among them (required without `outcomes`). -/
  errors : Option Nat := none
  /-- The outcome of each test item: `0` correct, `1` error. The checker counts them. -/
  outcomes : Option (Array Nat) := none
  /-- The claimed bound `pᵤ` on the error rate, between 0 and 1. -/
  bound : RatLit
  /-- The risk `α`, between 0 and 1: the confidence level is `1 − α`. -/
  risk : RatLit
  deriving FromJson, ToJson, Repr

/-- The data of a verified `error-rate-bound` certificate. -/
structure ErrorRateBoundData where
  /-- Number of test items. -/
  items : Nat
  /-- Number of errors. -/
  errors : Nat
  /-- The outcomes, when the certificate lists them. -/
  outcomes : Option (List Nat)
  /-- The bound `pᵤ`. -/
  bound : Rat
  /-- The risk `α`. -/
  risk : Rat

/-- The counts are those of the outcomes, when outcomes are listed: as many items as outcomes,
each `0` or `1`, and as many errors as outcomes that are `1`. -/
def Counted (outcomes : Option (List Nat)) (items errors : Nat) : Prop :=
  ∀ o, outcomes = some o →
    (∀ x ∈ o, x ≤ 1) ∧ items = o.length ∧ errors = Statistics.errorCount o

instance (outcomes : Option (List Nat)) (items errors : Nat) :
    Decidable (Counted outcomes items errors) :=
  match outcomes with
  | none => isTrue (fun _ h => nomatch h)
  | some o =>
    if h : (∀ x ∈ o, x ≤ 1) ∧ items = o.length ∧ errors = Statistics.errorCount o then
      isTrue (fun _ ho => by cases ho; exact h)
    else isFalse (fun hc => h (hc o rfl))

/-- A verified `error-rate-bound` certificate. -/
structure VerifiedErrorRateBound where
  /-- The data. -/
  data : ErrorRateBoundData
  /-- **Proof**: the counts are those of the listed outcomes. -/
  counted : Counted data.outcomes data.items data.errors
  /-- **Proof**: `0 ≤ pᵤ ≤ 1`. -/
  bound_mem : 0 ≤ data.bound ∧ data.bound ≤ 1
  /-- **Proof**: at most `k` errors has probability at most `α` at the error rate `pᵤ`. -/
  tail : Statistics.tailOk data.items data.errors data.bound data.risk = true

/-- Validate a raw `error-rate-bound` certificate. -/
def verifyErrorRateBound (c : ErrorRateBoundLit) : Except String VerifiedErrorRateBound := do
  unless c.kind = "error-rate-bound" do
    throw s!"kind: expected \"error-rate-bound\", got \"{c.kind}\""
  checkVector "bound, risk" #[c.bound, c.risk] 2
  let outcomes := c.outcomes.map Array.toList
  let (items, errors) ← match outcomes, c.items, c.errors with
    | some o, n?, k? =>
      match o.findIdx? (fun x => decide (1 < x)) with
      | some i => throw s!"outcomes[{i}]: an outcome is 0 (correct) or 1 (error)"
      | none =>
        let n := o.length
        let k := Statistics.errorCount o
        if n?.any (· != n) then
          throw s!"items: {n?.getD 0} given, but outcomes lists {n} items"
        if k?.any (· != k) then
          throw s!"errors: {k?.getD 0} given, but outcomes has {k} errors"
        pure (n, k)
    | none, some n, some k => pure (n, k)
    | none, _, _ => throw "give outcomes, or items and errors"
  let d : ErrorRateBoundData := ⟨items, errors, outcomes, c.bound.toRat, c.risk.toRat⟩
  unless d.errors ≤ d.items do
    throw s!"errors: {d.errors} errors in {d.items} items"
  unless decide (0 < d.risk ∧ d.risk < 1) do
    throw s!"risk: {showShort d.risk} must be between 0 and 1 (the confidence level is 1 − risk)"
  if hc : Counted d.outcomes d.items d.errors then
    if hb : 0 ≤ d.bound ∧ d.bound ≤ 1 then
      if ht : Statistics.tailOk d.items d.errors d.bound d.risk = true then pure ⟨d, hc, hb, ht⟩
      else
        let P := Statistics.binomCdfUp d.items d.errors d.bound
        throw s!"with an error rate of {showShort d.bound}, at most {d.errors} errors in \
          {d.items} items has probability {showShort P}, above the risk {showShort d.risk}: \
          the test set does not show that the error rate is at most {showShort d.bound} (a \
          larger bound, or more items, may)"
    else throw s!"bound: {showShort d.bound} must be between 0 and 1"
  else throw "outcomes: the counts do not match the outcomes"

/-- `verifyErrorRateBound` of a certificate's JSON value. -/
def verifyErrorRateBoundOfJson (j : Json) : Except String VerifiedErrorRateBound := do
  let c ← fromJson? (α := ErrorRateBoundLit) j
  verifyErrorRateBound c

/-- Parse a JSON string and `verifyErrorRateBound` it. -/
def verifyErrorRateBoundJson (s : String) : Except String VerifiedErrorRateBound := do
  let j ← Json.parse s
  verifyErrorRateBoundOfJson j

/-! ### Conformal coverage -/

/-- One test item of a `conformal-coverage` certificate. -/
structure ConformalTestLit where
  /-- The score of each label (position in the array, from 0) for this item. -/
  scores : Array RatLit
  /-- The item's true label, when known: the checker says whether its prediction set has it. -/
  label : Option Nat := none
  /-- The claimed prediction set (labels in increasing order): the checker compares it with
  the one it computes. -/
  set : Option (Array Nat) := none
  deriving FromJson, ToJson, Repr

/-- Raw (untrusted) `conformal-coverage` certificate. -/
structure ConformalCoverageLit where
  /-- Must be `"conformal-coverage"`. -/
  kind : String
  /-- The score of the true answer on each calibration item (small when the model fits). -/
  scores : Array RatLit
  /-- The miscoverage `α`, between 0 and 1: the coverage claimed is `1 − α`. -/
  risk : RatLit
  /-- The threshold `q`: at least the calibration score of rank `⌈(n + 1) (1 − α)⌉`. -/
  threshold : RatLit
  /-- Test items whose prediction sets the checker recomputes. -/
  tests : Option (Array ConformalTestLit) := none
  deriving FromJson, ToJson, Repr

/-- The data of a verified `conformal-coverage` certificate. -/
structure ConformalCoverageData where
  /-- The calibration scores. -/
  scores : List Rat
  /-- The miscoverage `α`. -/
  risk : Rat
  /-- The threshold `q`. -/
  threshold : Rat
  /-- The rank `k = ⌈(n + 1) (1 − α)⌉`, from 1. -/
  rank : Nat
  /-- The test items: the score of each label, and the true label when given. -/
  tests : List (List Rat × Option Nat)

namespace ConformalCoverageData

/-- The prediction set of each test item: the labels whose score is at most the threshold. -/
def sets (d : ConformalCoverageData) : List (List Nat) :=
  d.tests.map fun t => Statistics.predictionSet t.1 d.threshold

/-- How many test items have a true label. -/
def labelled (d : ConformalCoverageData) : Nat := d.tests.countP fun t => t.2.isSome

/-- How many test items have their true label in their prediction set: the label's score is
at most the threshold. -/
def covered (d : ConformalCoverageData) : Nat :=
  d.tests.countP fun t => match t.2 with
    | some y => decide (y < t.1.length ∧ t.1.getD y 0 ≤ d.threshold)
    | none => false

/-- Whether the threshold is the calibration score of rank `k` itself (fewer than `k` scores
strictly below it), not a larger number. -/
def exact (d : ConformalCoverageData) : Bool :=
  decide (Statistics.countLt d.scores d.threshold < d.rank)

end ConformalCoverageData

/-- A verified `conformal-coverage` certificate. -/
structure VerifiedConformalCoverage where
  /-- The data. -/
  data : ConformalCoverageData
  /-- **Proof**: `0 < α < 1`. -/
  risk_mem : 0 < data.risk ∧ data.risk < 1
  /-- **Proof**: the rank is at least `(n + 1) (1 − α)`. -/
  rank_ge : ((data.scores.length : Rat) + 1) * (1 - data.risk) ≤ (data.rank : Rat)
  /-- **Proof**: the rank is at most the number of calibration scores. -/
  rank_le : data.rank ≤ data.scores.length
  /-- **Proof**: at least `k` calibration scores are at or below the threshold. -/
  enough : data.rank ≤ Statistics.countLe data.scores data.threshold

/-- The calibration score of rank `k` from the smallest, by sorting: only for the messages of
refused certificates (nothing is proved about it). -/
def scoreOfRank (scores : List Rat) (k : Nat) : Rat :=
  (scores.mergeSort fun a b => decide (a ≤ b)).getD (k - 1) 0

/-- Read one test item and compare its claimed prediction set with the computed one. -/
def parseConformalTest (q : Rat) (i : Nat) (t : ConformalTestLit) :
    Except String (List Rat × Option Nat) := do
  if t.scores.any (·.den == 0) then throw s!"tests[{i}].scores: zero denominator"
  let s := t.scores.toList.map RatLit.toRat
  if let some y := t.label then
    unless y < s.length do
      throw s!"tests[{i}].label: label {y}, but the item has {s.length} scores"
  if let some claimed := t.set then
    let computed := Statistics.predictionSet s q
    unless claimed.toList == computed do
      throw s!"tests[{i}].set: the labels with a score at most {showShort q} are {computed}, \
        not {claimed.toList}"
  pure (s, t.label)

/-- Validate a raw `conformal-coverage` certificate. -/
def verifyConformalCoverage (c : ConformalCoverageLit) :
    Except String VerifiedConformalCoverage := do
  unless c.kind = "conformal-coverage" do
    throw s!"kind: expected \"conformal-coverage\", got \"{c.kind}\""
  checkVector "risk, threshold" #[c.risk, c.threshold] 2
  if c.scores.any (·.den == 0) then throw "scores: zero denominator"
  let scores := c.scores.toList.map RatLit.toRat
  let q := c.threshold.toRat
  let α := c.risk.toRat
  let n := scores.length
  let k := Statistics.conformalRank n α
  let tests ← (c.tests.getD #[]).toList.zipIdx.mapM fun (t, i) => parseConformalTest q i t
  let d : ConformalCoverageData := ⟨scores, α, q, k, tests⟩
  if hr : 0 < d.risk ∧ d.risk < 1 then
    if hg : ((d.scores.length : Rat) + 1) * (1 - d.risk) ≤ (d.rank : Rat) then
      if hl : d.rank ≤ d.scores.length then
        if he : d.rank ≤ Statistics.countLe d.scores d.threshold then pure ⟨d, hr, hg, hl, he⟩
        else
          throw s!"threshold: only {Statistics.countLe d.scores d.threshold} of the {n} \
            calibration scores are at most {showShort q}, fewer than the rank {k} = \
            ⌈({n} + 1) (1 − {showShort α})⌉: the threshold must be at least the score of \
            rank {k}, {exactText (scoreOfRank scores k)}"
      else
        throw s!"scores: {n} calibration scores are too few for a coverage of \
          {showShort (1 - α)}: the rank ⌈({n} + 1) (1 − {showShort α})⌉ = {k} is above {n} \
          (the threshold would be infinite; give more calibration items or a larger risk)"
    else throw s!"risk: the rank {k} is below ({n} + 1) (1 − {showShort α})"
  else throw s!"risk: {showShort α} must be between 0 and 1 (the coverage is 1 − risk)"

/-- `verifyConformalCoverage` of a certificate's JSON value. -/
def verifyConformalCoverageOfJson (j : Json) : Except String VerifiedConformalCoverage := do
  let c ← fromJson? (α := ConformalCoverageLit) j
  verifyConformalCoverage c

/-- Parse a JSON string and `verifyConformalCoverage` it. -/
def verifyConformalCoverageJson (s : String) : Except String VerifiedConformalCoverage := do
  let j ← Json.parse s
  verifyConformalCoverageOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CoreStatisticsConformal

open Englib.Run Englib.Cert

/-- Checks `error-rate-bound` certificates. -/
def checkErrorRateBound : KindCheck := .json fun j => do
  let V ← verifyErrorRateBoundOfJson j
  let d := V.data
  let counted := if d.outcomes.isSome then " (counted from the outcomes)" else ""
  pure ("bounded",
    s!"  (error rate at most {showShort d.bound}, accuracy at least {showShort (1 - d.bound)}, \
      at confidence {showShort (1 - d.risk)}: {d.errors} errors in {d.items} test \
      items{counted} has probability at most {showShort d.risk} for every larger error rate; ",
    ["the test items are independent draws from the population the model is used on (the \
       binomial model), not used to fit or to select the model",
      "every test item counted, with its outcome judged correctly (no item left out after \
       the fact)",
      "one bound claimed from this test set (several claims need a correction)"])

/-- Checks `conformal-coverage` certificates. -/
def checkConformalCoverage : KindCheck := .json fun j => do
  let V ← verifyConformalCoverageOfJson j
  let d := V.data
  let n := d.scores.length
  let which := if d.exact then s!"the calibration score of rank {d.rank} of {n}"
    else s!"above the calibration score of rank {d.rank} of {n}"
  let sizes := d.sets.foldl (fun a s => a + s.length) 0
  let tests := if d.tests.isEmpty then "" else
    s!"; {d.tests.length} prediction sets recomputed, {sizes} labels in all" ++
      (if d.labelled == 0 then "" else
        s!", {d.covered} of {d.labelled} true labels in their set")
  pure ("covered",
    s!"  (coverage at least {showShort (1 - d.risk)} with the threshold \
      {showShort d.threshold}, {which}{tests}; ",
    ["the calibration items and the items met in use are exchangeable (as independent draws \
       from one population are), and the calibration items were not used to fit the model",
      "the scores are those of the deployed model, and the calibration scores those of the \
       true answers",
      "the threshold comes from a rule fixed before the calibration scores were seen, which \
       never goes below the calibration score of that rank (not a value picked after looking \
       at the data)",
      "the coverage is on average over calibration sets and new items, not for each input \
       or each class"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "error-rate-bound", check := checkErrorRateBound },
  { kind := "conformal-coverage", check := checkConformalCoverage }]

end Englib.Cert.Kinds.CoreStatisticsConformal
