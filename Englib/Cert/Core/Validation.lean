/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Core.Validation.AreaMetric.Defs
public import Englib.Core.Validation.Comparison.Defs
public import Englib.Core.Validation.Paired.Defs

/-!
# Validation metric certificates (JSON)

An `area-metric` certificate compares the samples of a model's prediction with measured data. The
claim: the area between their distributions (the area metric, `Englib.Core.Validation.AreaMetric`)
is at most `maxArea`, a requirement set by the user for the intended use. With `modelHigh`, each
model sample is an interval `[model[i], modelHigh[i]]` and the prediction a probability box.

```json
{ "kind": "area-metric", "model": [ {...}, ... ], "data": [ {...}, ... ],
  "maxArea": {...}, "quantity": "peak pressure", "units": "kPa" }
```

A `validation-comparison` certificate compares one simulation result with one experimental value
(`Englib.Core.Validation.Comparison`, after ASME V&V 20-2009). The claim: the bound on the
model error, `U_val + |E|`, is at most `maxModelError`, the user's requirement. The report says
which case applies: 1A (`|E| ≥ 7 U_val`: `E`
estimates the model error) or 2\* (the model error is within the noise of the exercise).

```json
{ "kind": "validation-comparison", "rule": "validation-conservative-v1", "simulation": {...},
  "data": {...}, "uNum": {...}, "uInput": {...}, "uData": {...}, "maxModelError": {...} }
```

A `paired-comparison` certificate compares simulated and measured values of one quantity at the
same sites (`Englib.Core.Validation.Paired`: activation times at the sites of a map, for
example). The claim: the RMS error is at most `maxRms`, Pearson's correlation is at least
`minCorrelation`, or both; the thresholds are the user's.

```json
{ "kind": "paired-comparison", "pairs": [ {"simulated": {...}, "measured": {...}}, ... ],
  "maxRms": {...}, "minCorrelation": {...}, "quantity": "activation time", "units": "ms" }
```

## Main definitions

* `Cert.PairedComparisonLit`, `Cert.VerifiedPairedComparison`,
  `Cert.verifyPairedComparisonJson`.
* `Cert.AreaMetricLit`, `Cert.VerifiedAreaMetric`, `Cert.verifyAreaMetricJson`.
* `Cert.ValidationComparisonLit`, `Cert.VerifiedValidationComparison`,
  `Cert.verifyValidationComparisonJson`.

## Main statements

* `Cert.VerifiedPairedComparison.rms_le`, `Cert.VerifiedPairedComparison.le_pearson`
  (in `Meaning`): **the RMS error is at most `maxRms` and Pearson's coefficient at least
  `minCorrelation`**, for the real square roots.
* `Cert.VerifiedAreaMetric.le`: **the area metric, an integral over the real line, is at most
  `maxArea`** (and `VerifiedAreaMetric.eq` gives its exact value).
* `Cert.VerifiedValidationComparison.bound`: **`U_val + |E| ≤ maxModelError`**, with the real
  square root; so any model error in `E ± U_val` is at most `maxModelError` in absolute value
  (`VerifiedValidationComparison.model_error_le`).

## Tags

certificate, JSON, validation metric, area metric, probability box, ASME V&V 20, RMS error,
correlation
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

open Englib.AreaMetric

/-- Raw (untrusted) `area-metric` certificate. -/
structure AreaMetricLit where
  /-- Must be `"area-metric"`. -/
  kind : String
  /-- Samples of the model's prediction (the lower ends, with `modelHigh`). -/
  model : Array RatLit
  /-- Upper ends of the model's interval samples, same length as `model`. -/
  modelHigh : Option (Array RatLit) := none
  /-- Measured values. -/
  data : Array RatLit
  /-- Largest acceptable area, in the units of the quantity (the user's requirement). -/
  maxArea : RatLit
  /-- What is compared (for the report). -/
  quantity : Option String := none
  /-- Units of the quantity (for the report). -/
  units : Option String := none
  deriving FromJson, ToJson, Repr

/-- The check: nonempty lists, breakpoints that fit the samples, and the area at most `m`. -/
def AreaMetricCheck (lo hi ys : List Rat) (b : Rat) (rest : List Rat) (m : Rat) : Prop :=
  lo ≠ [] ∧ hi ≠ [] ∧ ys ≠ [] ∧ Breaks (lo ++ hi ++ ys) b rest ∧ areaSumQ lo hi ys b rest ≤ m

instance (lo hi ys : List Rat) (b : Rat) (rest : List Rat) (m : Rat) :
    Decidable (AreaMetricCheck lo hi ys b rest m) := by
  unfold AreaMetricCheck; infer_instance

/-- A verified `area-metric` certificate. -/
structure VerifiedAreaMetric where
  /-- Model samples (lower ends). -/
  lo : List Rat
  /-- Upper ends (equal to `lo` for point samples). -/
  hi : List Rat
  /-- Data. -/
  ys : List Rat
  /-- First breakpoint. -/
  b : Rat
  /-- Other breakpoints. -/
  rest : List Rat
  /-- Largest acceptable area. -/
  m : Rat
  /-- **Proof** of the check. -/
  ok : AreaMetricCheck lo hi ys b rest m

/-- A sorted list without its repeats (each value once). -/
def dropRepeats : List Rat → List Rat
  | a :: b :: t => if a = b then dropRepeats (b :: t) else a :: dropRepeats (b :: t)
  | l => l

/-- The breakpoints of the samples: sorted, without repeats. -/
def breakpoints (xs : List Rat) : List Rat :=
  dropRepeats (xs.mergeSort (fun a b => decide (a ≤ b)))

/-- Validate a raw `area-metric` certificate. -/
def verifyAreaMetric (cert : AreaMetricLit) : Except String VerifiedAreaMetric := do
  unless cert.kind = "area-metric" do
    throw s!"kind: expected \"area-metric\", got \"{cert.kind}\""
  unless 0 < cert.model.size do throw "model: at least one sample needed"
  unless 0 < cert.data.size do throw "data: at least one value needed"
  checkVector "model" cert.model cert.model.size
  checkVector "data" cert.data cert.data.size
  checkVector "maxArea" #[cert.maxArea] 1
  let lo := cert.model.toList.map RatLit.toRat
  let hi ← match cert.modelHigh with
    | none => pure lo
    | some h => do
      unless h.size = cert.model.size do
        throw s!"modelHigh: {h.size} values for {cert.model.size} model samples"
      checkVector "modelHigh" h h.size
      let hi := h.toList.map RatLit.toRat
      for l in lo, u in hi, i in [0:lo.length] do
        unless decide (l ≤ u) do
          throw s!"modelHigh[{i}]: {showShort u} is below model[{i}] = {showShort l}"
      pure hi
  let ys := cert.data.toList.map RatLit.toRat
  let m := cert.maxArea.toRat
  match breakpoints (lo ++ hi ++ ys) with
  | [] => throw "internal: no breakpoints"
  | b :: rest =>
    if hok : AreaMetricCheck lo hi ys b rest m then
      pure ⟨lo, hi, ys, b, rest, m, hok⟩
    else
      unless decide (Breaks (lo ++ hi ++ ys) b rest) do throw "internal: breakpoints"
      let u := cert.units.map (" " ++ ·) |>.getD ""
      throw s!"area metric: {showShort (areaSumQ lo hi ys b rest)}{u}, above maxArea = \
        {showShort m}{u}"

/-- `verifyAreaMetric` of a certificate's JSON value. -/
def verifyAreaMetricOfJson (j : Json) : Except String VerifiedAreaMetric := do
  let cert ← fromJson? (α := AreaMetricLit) j
  verifyAreaMetric cert

/-- Parse a JSON string and `verifyAreaMetric` it. -/
def verifyAreaMetricJson (s : String) : Except String VerifiedAreaMetric := do
  let j ← Json.parse s
  verifyAreaMetricOfJson j

/-! ### Validation comparison (after ASME V&V 20-2009) -/

open Englib.Comparison in
/-- The rules of the `validation-comparison` kind and their aggregations of `U_val`. -/
def comparisonRules : List (String × Aggregation) :=
  [("validation-rss-v1", .rss), ("validation-conservative-v1", .conservative)]

/-- Raw (untrusted) `validation-comparison` certificate. -/
structure ValidationComparisonLit where
  /-- Must be `"validation-comparison"`. -/
  kind : String
  /-- `"validation-rss-v1"` (root-sum-square) or `"validation-conservative-v1"` (conservative). -/
  rule : String
  /-- Simulation result `S`. -/
  simulation : RatLit
  /-- Experimental value `D`, same quantity and units. -/
  data : RatLit
  /-- Numerical uncertainty `U_num` (for example a grid convergence index), at least `0`. -/
  uNum : RatLit
  /-- Uncertainty from the simulation inputs `U_input`, at least `0`. -/
  uInput : RatLit
  /-- Experimental uncertainty `U_D`, at least `0`. -/
  uData : RatLit
  /-- Largest acceptable model error, in absolute value (the user's requirement). -/
  maxModelError : RatLit
  /-- What is compared (for the report). -/
  quantity : Option String := none
  /-- Units (for the report). -/
  units : Option String := none
  deriving FromJson, ToJson, Repr

open Englib.Comparison in
/-- The check: nonnegative uncertainties and `U_val + |E| ≤ maxModelError`. -/
def ValidationComparisonCheck (agg : Aggregation) (S D un ui ud m : Rat) : Prop :=
  0 ≤ un ∧ 0 ≤ ui ∧ 0 ≤ ud ∧ UValLe agg un ui ud (m - (S - D).abs)

instance (agg : Comparison.Aggregation) (S D un ui ud m : Rat) :
    Decidable (ValidationComparisonCheck agg S D un ui ud m) := by
  unfold ValidationComparisonCheck; infer_instance

/-- A verified `validation-comparison` certificate. -/
structure VerifiedValidationComparison where
  /-- The aggregation of `U_val`. -/
  agg : Comparison.Aggregation
  /-- Simulation result. -/
  S : Rat
  /-- Experimental value. -/
  D : Rat
  /-- Numerical uncertainty. -/
  un : Rat
  /-- Input uncertainty. -/
  ui : Rat
  /-- Experimental uncertainty. -/
  ud : Rat
  /-- Largest acceptable model error. -/
  m : Rat
  /-- **Proof** of the check. -/
  ok : ValidationComparisonCheck agg S D un ui ud m

/-- A rational as a float, for messages only. -/
def comparisonFloat (q : Rat) : Float := Float.ofInt (q * 2 ^ 64).floor / Float.ofNat (2 ^ 64)

open Englib.Comparison in
/-- `U_val` in floating point (for messages only). -/
def approxUVal (agg : Aggregation) (un ui ud : Rat) : Float :=
  comparisonFloat (offset agg un) + Float.sqrt (comparisonFloat (radicand agg un ui ud))

open Englib.Comparison in
/-- Whether case 1A applies, `case1AFactor · U_val ≤ |E|`, decided exactly. -/
def isCase1A (agg : Aggregation) (S D un ui ud : Rat) : Bool :=
  decide (UValLe agg un ui ud ((S - D).abs / case1AFactor))

/-- Validate a raw `validation-comparison` certificate. -/
def verifyValidationComparison (cert : ValidationComparisonLit) :
    Except String VerifiedValidationComparison := do
  unless cert.kind = "validation-comparison" do
    throw s!"kind: expected \"validation-comparison\", got \"{cert.kind}\""
  let some (_, agg) := comparisonRules.find? (·.1 = cert.rule) | do
    let known := ", ".intercalate (comparisonRules.map (·.1))
    throw s!"rule: \"{cert.rule}\" is unknown; the known rules are {known}"
  checkVector "values" #[cert.simulation, cert.data, cert.uNum, cert.uInput, cert.uData,
    cert.maxModelError] 6
  let S := cert.simulation.toRat
  let D := cert.data.toRat
  let un := cert.uNum.toRat
  let ui := cert.uInput.toRat
  let ud := cert.uData.toRat
  let m := cert.maxModelError.toRat
  for (n, x) in [("uNum", un), ("uInput", ui), ("uData", ud)] do
    unless decide (0 ≤ x) do throw s!"{n}: {showShort x} is negative"
  if hok : ValidationComparisonCheck agg S D un ui ud m then
    pure ⟨agg, S, D, un, ui, ud, m, hok⟩
  else
    let u := cert.units.map (" " ++ ·) |>.getD ""
    let uv := approxUVal agg un ui ud
    let hint :=
      if decide (Comparison.UValLe agg un ui ud m) then
        "the comparison error is too large for the requirement"
      else
        "U_val alone exceeds the requirement: the validation exercise is too uncertain to \
          decide (reduce the numerical, input or experimental uncertainty)"
    throw s!"model error bound: U_val + |E| ≈ {uv + comparisonFloat (S - D).abs}{u} (U_val ≈ \
      {uv}, E = {showShort (S - D)}), above maxModelError = {showShort m}{u}; \
      {hint}"

/-- `verifyValidationComparison` of a certificate's JSON value. -/
def verifyValidationComparisonOfJson (j : Json) :
    Except String VerifiedValidationComparison := do
  let cert ← fromJson? (α := ValidationComparisonLit) j
  verifyValidationComparison cert

/-- Parse a JSON string and `verifyValidationComparison` it. -/
def verifyValidationComparisonJson (s : String) :
    Except String VerifiedValidationComparison := do
  let j ← Json.parse s
  verifyValidationComparisonOfJson j


/-! ### Paired comparison: RMS error and correlation -/

/-- One site of a `paired-comparison` certificate. -/
structure PairLit where
  /-- The simulated value. -/
  simulated : RatLit
  /-- The measured value, same quantity and units. -/
  measured : RatLit
  /-- The name of the site (for the report). -/
  site : Option String := none
  deriving FromJson, ToJson, Repr

/-- Raw (untrusted) `paired-comparison` certificate. -/
structure PairedComparisonLit where
  /-- Must be `"paired-comparison"`. -/
  kind : String
  /-- The sites, at least one (at least two with `minCorrelation`). -/
  pairs : Array PairLit
  /-- Largest acceptable RMS error, in the units of the quantity (the user's requirement). -/
  maxRms : Option RatLit := none
  /-- Smallest acceptable Pearson coefficient, in `[0, 1]` (the user's requirement). -/
  minCorrelation : Option RatLit := none
  /-- What is compared (for the report). -/
  quantity : Option String := none
  /-- Units of the quantity (for the report). -/
  units : Option String := none
  deriving FromJson, ToJson, Repr

/-- `p b` when a value `b` is given, `True` otherwise. -/
def OptHolds (p : Rat → Prop) : Option Rat → Prop
  | none => True
  | some b => p b

instance {p : Rat → Prop} [DecidablePred p] : (o : Option Rat) → Decidable (OptHolds p o)
  | none => isTrue trivial
  | some b => inferInstanceAs (Decidable (p b))

open Englib.Paired in
/-- The check: at least one pair and one requirement, the RMS error at most `b` when `b` is
given, and Pearson's coefficient at least `r`, with `r ≤ 1`, when `r` is given. -/
def PairedCheck (xs : List (Rat × Rat)) (b? r? : Option Rat) : Prop :=
  xs ≠ [] ∧ (b?.isSome ∨ r?.isSome) ∧ OptHolds (RmsLe xs) b? ∧
    OptHolds (fun r => CorrGe xs r ∧ r ≤ 1) r?

instance (xs : List (Rat × Rat)) (b? r? : Option Rat) : Decidable (PairedCheck xs b? r?) := by
  unfold PairedCheck; infer_instance

/-- A verified `paired-comparison` certificate. -/
structure VerifiedPairedComparison where
  /-- The pairs `(simulated, measured)`. -/
  xs : List (Rat × Rat)
  /-- Largest acceptable RMS error, if given. -/
  b? : Option Rat
  /-- Smallest acceptable correlation, if given. -/
  r? : Option Rat
  /-- **Proof** of the check. -/
  ok : PairedCheck xs b? r?

open Englib.Paired in
/-- The RMS error in floating point (for messages only). -/
def approxRms (xs : List (Rat × Rat)) : Float :=
  Float.sqrt (comparisonFloat (sse xs / xs.length))

open Englib.Paired in
/-- Pearson's coefficient in floating point (for messages only). -/
def approxPearson (xs : List (Rat × Rat)) : Float :=
  comparisonFloat (covN xs) /
    Float.sqrt (comparisonFloat (varSimN xs) * comparisonFloat (varMeasN xs))

/-- The site with the largest `|s − m|` and that difference (for messages only). -/
def worstSite (ps : Array PairLit) : String × Rat :=
  ps.foldl (init := ("", 0)) fun (acc : String × Rat) (p : PairLit) =>
    let d := p.simulated.toRat - p.measured.toRat
    if acc.2.abs < d.abs then (p.site.getD "(unnamed)", d) else acc

/-- Validate a raw `paired-comparison` certificate. -/
def verifyPairedComparison (cert : PairedComparisonLit) :
    Except String VerifiedPairedComparison := do
  unless cert.kind = "paired-comparison" do
    throw s!"kind: expected \"paired-comparison\", got \"{cert.kind}\""
  if cert.pairs.isEmpty then throw "pairs: at least one pair is needed"
  for p in cert.pairs, i in [0:cert.pairs.size] do
    if p.simulated.den == 0 || p.measured.den == 0 then
      throw s!"pairs[{i}]: zero denominator"
  if cert.maxRms.isNone && cert.minCorrelation.isNone then
    throw "maxRms, minCorrelation: give at least one requirement"
  for (n, x?) in [("maxRms", cert.maxRms), ("minCorrelation", cert.minCorrelation)] do
    if let some x := x? then
      if x.den == 0 then throw s!"{n}: zero denominator"
      unless decide (0 ≤ x.toRat) do throw s!"{n}: {showShort x.toRat} is negative"
  let xs := cert.pairs.toList.map fun p => (p.simulated.toRat, p.measured.toRat)
  let b? := cert.maxRms.map (·.toRat)
  let r? := cert.minCorrelation.map (·.toRat)
  if let some r := r? then
    unless decide (r ≤ 1) do throw s!"minCorrelation: {showShort r} is above 1"
    if xs.length < 2 then throw "pairs: a correlation needs at least two pairs"
  if hok : PairedCheck xs b? r? then
    pure ⟨xs, b?, r?, hok⟩
  else
    let u := cert.units.map (" " ++ ·) |>.getD ""
    let (site, d) := worstSite cert.pairs
    let worst := s!"the largest difference is {showShort d}{u}, at site {site}"
    if let some b := b? then
      unless decide (Paired.RmsLe xs b) do
        throw s!"RMS error ≈ {approxRms xs}{u}, above maxRms = {showShort b}{u}; {worst}"
    if r?.isSome then
      unless decide (0 < Paired.varSimN xs ∧ 0 < Paired.varMeasN xs) do
        throw "pairs: the simulated or the measured values are all equal; the correlation is \
          undefined"
    throw s!"Pearson's coefficient ≈ {approxPearson xs}, below minCorrelation = \
      {showShort (r?.getD 0)}: the pattern of the measurements is not reproduced"

/-- `verifyPairedComparison` of a certificate's JSON value. -/
def verifyPairedComparisonOfJson (j : Json) : Except String VerifiedPairedComparison := do
  let cert ← fromJson? (α := PairedComparisonLit) j
  verifyPairedComparison cert

/-- Parse a JSON string and `verifyPairedComparison` it. -/
def verifyPairedComparisonJson (s : String) : Except String VerifiedPairedComparison := do
  let j ← Json.parse s
  verifyPairedComparisonOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CoreValidation

open Englib.Run Englib.Cert Englib.AreaMetric

/-- Checks `area-metric` certificates. -/
def checkAreaMetric : KindCheck := .json fun j => do
  let V ← verifyAreaMetricOfJson j
  pure ("within",
    s!"  (area metric {showShort (areaSumQ V.lo V.hi V.ys V.b V.rest)} ≤ {showShort V.m}, \
      {V.lo.length} model samples, {V.ys.length} measurements; ",
    ["the model samples and the data describe the same quantity in the same conditions",
      "the measurements and their uncertainty are the experimenters' (the checker trusts the \
        values)",
      "the required area for the intended use is the user's; with few samples the area is \
        itself uncertain"])

/-- Checks `validation-comparison` certificates. -/
def checkValidationComparison : KindCheck := .json fun j => do
  let V ← verifyValidationComparisonOfJson j
  let E := V.S - V.D
  let case := if isCase1A V.agg V.S V.D V.un V.ui V.ud then
      "case 1A: |E| ≥ 7 U_val, E estimates the model error"
    else "case 2*: the model error is within the noise of the exercise"
  pure ("within",
    s!"  (E = S − D = {showShort E}, U_val ≈ {approxUVal V.agg V.un V.ui V.ud}, \
      U_val + |E| ≤ {showShort V.m}; {case}; ",
    ["S and D are the same quantity at the same conditions, and the uncertainties are \
        estimated as in ASME V&V 20-2009 (the checker trusts the values)",
      "the model error is probably, not certainly, in E ± U_val (about 95 % with expanded \
        uncertainties)",
      "one set point: the domain of validation and any extrapolation to the application are \
        separate questions"])

/-- Checks `paired-comparison` certificates. -/
def checkPairedComparison : KindCheck := .json fun j => do
  let V ← verifyPairedComparisonOfJson j
  let rms := V.b?.map (fun b => s!"RMS error ≈ {approxRms V.xs} ≤ {showShort b}, ") |>.getD ""
  let cor := V.r?.map (fun r => s!"Pearson r ≈ {approxPearson V.xs} ≥ {showShort r}, ")
    |>.getD ""
  pure ("within",
    s!"  ({rms}{cor}bias {showShort (Paired.bias V.xs)}, {V.xs.length} sites; ",
    ["the simulated and measured values are the same quantity at the same sites (registration \
        of the model to the measurements is the user's)",
      "the measurements are the experimenters' (the checker trusts the values and ignores their \
        uncertainty)",
      "the thresholds for the intended use are the user's (Pathmanathan and Gray 2018 give \
        none)"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "area-metric", check := checkAreaMetric },
  { kind := "paired-comparison", check := checkPairedComparison },
  { kind := "validation-comparison", check := checkValidationComparison }]

end Englib.Cert.Kinds.CoreValidation
