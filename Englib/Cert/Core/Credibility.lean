/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Core.Credibility.Defs

/-!
# Simulation maturity and credibility certificates (JSON)

A `pcmm` certificate records the maturity assessment of a simulation effort for an application,
with the predictive capability maturity model (`Englib.Core.Credibility`; Sandia report
SAND2007-5948, Section 4): six scores from 0 to 3 in tenths, the project's six required scores, and
the evidence behind each score (references, for example to other certificates). The claim: every
element meets its requirement.

```json
{ "kind": "pcmm", "rule": "pcmm-v1", "application": "...",
  "assessed": [ {...} × 6 ], "required": [ {...} × 6 ],
  "evidence": [ { "element": 3, "reference": "certificates/order_of_accuracy.json" } ] }
```

The elements, in order: representation and geometric fidelity, physics and material model
fidelity, code verification, solution verification, model validation, uncertainty
quantification and sensitivity analysis.

A `nasa-credibility` certificate records an assessment of NASA-STD-7009B (2024): the levels of
the five M&S capability factors (4.2.1.8, [M&S 48]) or of the six M&S results factors (4.3.6.1,
[M&S 31]), on the labels 0 to 4 of Appendix E, with the project's thresholds ([M&S 43e]). The
claim: no factor has a gap to its threshold. The factors are never combined (Appendix E.2).

```json
{ "kind": "nasa-credibility", "rule": "nasa-std-7009b-2024", "assessment": "results",
  "application": "...", "assessed": [3, 2, 2, 3, 2, 3], "thresholds": [2, 2, 2, 2, 2, 2] }
```

A `risk-informed-credibility` certificate records a credibility plan or assessment following the
FDA guidance *Assessing the Credibility of Computational Modeling and Simulation in Medical
Device Submissions* (United States, 17 November 2023; after ASME V&V 40): model influence and
decision consequence, the model risk they give (Figure 2, or the project's grid), and for each
credibility factor its gradation, the level commensurate with model risk, the goal and/or the
assessed level, and a rationale. The claim: the risk follows from the grades, every level below
the commensurate one has a rationale (Step 5.3), and every assessed level reaches its goal.

```json
{ "kind": "risk-informed-credibility", "rule": "fda-2023-cmns-credibility",
  "application": "...", "modelInfluence": "medium", "decisionConsequence": "low",
  "modelRisk": "low-medium",
  "factors": [ { "name": "test samples", "levels": 5, "commensurate": 3, "goal": 2,
                 "rationale": "...", "evidence": ["certificates/..."] } ] }
```

## Main definitions

* `Cert.PcmmLit`, `Cert.VerifiedPcmm`, `Cert.verifyPcmmJson`.
* `Cert.NasaCredibilityLit`, `Cert.VerifiedNasaCredibility`, `Cert.verifyNasaCredibilityJson`.
* `Cert.RiskCredibilityLit`, `Cert.VerifiedRiskCredibility`, `Cert.verifyRiskCredibilityJson`.

## Main statements

* `Cert.VerifiedPcmm.meets` (in `Englib.Cert.Core.Credibility.Meaning`): **every element is green:
  its assessment meets its requirement**.
* `Cert.VerifiedNasaCredibility.meets` (in `Englib.Cert.Core.Credibility.Meaning`): **every factor
  reaches its threshold**.

## Tags

certificate, JSON, PCMM, credibility, maturity model, NASA-STD-7009B, ASME V&V 40, FDA
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

open Englib.Credibility

/-- The rule of the `pcmm` kind. -/
def pcmmRule : String := "pcmm-v1"

/-- The six elements of the PCMM, in order (SAND2007-5948, Table 1). -/
def pcmmElements : List String :=
  ["representation and geometric fidelity", "physics and material model fidelity",
    "code verification", "solution verification", "model validation",
    "uncertainty quantification and sensitivity analysis"]

/-- One piece of evidence for an element. -/
structure PcmmEvidenceLit where
  /-- Element number, 1 to 6. -/
  element : Nat
  /-- What supports the score: a certificate, a report, a data set. -/
  reference : String
  deriving FromJson, ToJson, Repr

/-- Raw (untrusted) `pcmm` certificate. -/
structure PcmmLit where
  /-- Must be `"pcmm"`. -/
  kind : String
  /-- Must be `"pcmm-v1"`. -/
  rule : String
  /-- The application of interest. -/
  application : String
  /-- Assessed maturity of the six elements. -/
  assessed : Array RatLit
  /-- Required maturity of the six elements, for the intended use. -/
  required : Array RatLit
  /-- Evidence behind the scores. -/
  evidence : Array PcmmEvidenceLit := #[]
  deriving FromJson, ToJson, Repr

/-- The check: six scores of each kind, on the scale, and each requirement met. -/
def PcmmCheck (a r : List Rat) : Prop :=
  a.length = 6 ∧ r.length = 6 ∧ (∀ s ∈ a, InScale s) ∧ (∀ s ∈ r, InScale s) ∧
    ∀ p ∈ a.zip r, colour p.1 p.2 = .green

instance (a r : List Rat) : Decidable (PcmmCheck a r) := by unfold PcmmCheck; infer_instance

/-- A verified `pcmm` certificate. -/
structure VerifiedPcmm where
  /-- The application. -/
  application : String
  /-- Assessed scores. -/
  a : List Rat
  /-- Required scores. -/
  r : List Rat
  /-- Number of evidence references. -/
  evidence : Nat
  /-- **Proof** of the check. -/
  ok : PcmmCheck a r

/-- The name of a colour. -/
def colourName : Colour → String
  | .green => "green"
  | .yellow => "yellow"
  | .pink => "pink"
  | .red => "red"

/-- Validate a raw `pcmm` certificate. -/
def verifyPcmm (cert : PcmmLit) : Except String VerifiedPcmm := do
  unless cert.kind = "pcmm" do throw s!"kind: expected \"pcmm\", got \"{cert.kind}\""
  unless cert.rule = pcmmRule do
    throw s!"rule: \"{cert.rule}\" is unknown; the known rule is \"{pcmmRule}\""
  checkVector "assessed" cert.assessed 6
  checkVector "required" cert.required 6
  let a := cert.assessed.toList.map RatLit.toRat
  let r := cert.required.toList.map RatLit.toRat
  for s in a, i in [0:6] do
    unless decide (InScale s) do
      throw s!"assessed[{i}]: {showShort s} is not a maturity score (0 to 3, in tenths)"
  for s in r, i in [0:6] do
    unless decide (InScale s) do
      throw s!"required[{i}]: {showShort s} is not a maturity score (0 to 3, in tenths)"
  for e in cert.evidence do
    unless 1 ≤ e.element ∧ e.element ≤ 6 do
      throw s!"evidence: element {e.element} is not 1 to 6"
  if hok : PcmmCheck a r then
    pure ⟨cert.application, a, r, cert.evidence.size, hok⟩
  else
    let short := ((a.zip r).zip pcmmElements).filterMap fun ((x, y), n) =>
      if colour x y = .green then none
      else some s!"{n} {showShort x} < {showShort y} ({colourName (colour x y)})"
    throw s!"requirements not met (SAND2007-5948, Section 5.1): {"; ".intercalate short}"

/-- `verifyPcmm` of a certificate's JSON value. -/
def verifyPcmmOfJson (j : Json) : Except String VerifiedPcmm := do
  let cert ← fromJson? (α := PcmmLit) j
  verifyPcmm cert

/-- Parse a JSON string and `verifyPcmm` it. -/
def verifyPcmmJson (s : String) : Except String VerifiedPcmm := do
  let j ← Json.parse s
  verifyPcmmOfJson j

/-! ### NASA-STD-7009B assessments -/

/-- The rule of the `nasa-credibility` kind. -/
def nasaRule : String := "nasa-std-7009b-2024"

/-- The factors of the M&S capability assessment (NASA-STD-7009B, 4.2.1.8, [M&S 48]). -/
def nasaCapabilityFactors : List String :=
  ["M&S data pedigree", "M&S verification", "M&S validation",
    "M&S development technical review", "M&S development process/product management"]

/-- The factors of the M&S results assessment (NASA-STD-7009B, 4.3.6.1, [M&S 31]). -/
def nasaResultsFactors : List String :=
  ["M&S use assessment", "M&S input pedigree", "M&S uncertainty characterization",
    "M&S results robustness", "M&S use/analysis technical review",
    "M&S use process/product management"]

/-- The factors of an assessment, `"capability"` or `"results"`. -/
def nasaFactors : String → Option (List String)
  | "capability" => some nasaCapabilityFactors
  | "results" => some nasaResultsFactors
  | _ => none

/-- One piece of evidence for a factor. -/
structure NasaEvidenceLit where
  /-- Factor number, from 1. -/
  factor : Nat
  /-- What supports the level: a certificate, a report, a review record. -/
  reference : String
  deriving FromJson, ToJson, Repr

/-- Raw (untrusted) `nasa-credibility` certificate. -/
structure NasaCredibilityLit where
  /-- Must be `"nasa-credibility"`. -/
  kind : String
  /-- Must be `"nasa-std-7009b-2024"`. -/
  rule : String
  /-- `"capability"` (5 factors, [M&S 48]) or `"results"` (6 factors, [M&S 31]). -/
  assessment : String
  /-- The M&S and its use. -/
  application : String
  /-- Assessed level of each factor, in the order of the standard, 0 to 4. -/
  assessed : Array Nat
  /-- Threshold of each factor set by the project ([M&S 43e]), 0 to 4. -/
  thresholds : Array Nat
  /-- Evidence behind the levels. -/
  evidence : Array NasaEvidenceLit := #[]
  deriving FromJson, ToJson, Repr

/-- The check: `n` levels and thresholds on the labels, and no gap. -/
def NasaCheck (n : Nat) (a t : List Nat) : Prop :=
  a.length = n ∧ t.length = n ∧ (∀ x ∈ a, x ≤ nasaMaxLevel) ∧ (∀ x ∈ t, x ≤ nasaMaxLevel) ∧
    ∀ p ∈ a.zip t, nasaGap p.1 p.2 = 0

instance (n : Nat) (a t : List Nat) : Decidable (NasaCheck n a t) := by
  unfold NasaCheck; infer_instance

/-- A verified `nasa-credibility` certificate. -/
structure VerifiedNasaCredibility where
  /-- `"capability"` or `"results"`. -/
  assessment : String
  /-- The application. -/
  application : String
  /-- Number of factors. -/
  n : Nat
  /-- Assessed levels. -/
  a : List Nat
  /-- Thresholds. -/
  t : List Nat
  /-- Number of evidence references. -/
  evidence : Nat
  /-- **Proof** of the check. -/
  ok : NasaCheck n a t

/-- Validate a raw `nasa-credibility` certificate. -/
def verifyNasaCredibility (cert : NasaCredibilityLit) : Except String VerifiedNasaCredibility := do
  unless cert.kind = "nasa-credibility" do
    throw s!"kind: expected \"nasa-credibility\", got \"{cert.kind}\""
  unless cert.rule = nasaRule do
    throw s!"rule: \"{cert.rule}\" is unknown; the known rule is \"{nasaRule}\""
  let some names := nasaFactors cert.assessment |
    throw s!"assessment: \"{cert.assessment}\" is neither \"capability\" nor \"results\""
  let n := names.length
  unless cert.assessed.size = n do
    throw s!"assessed: {cert.assessed.size} levels, the {cert.assessment} assessment has {n} \
      factors"
  unless cert.thresholds.size = n do
    throw s!"thresholds: {cert.thresholds.size} values, the {cert.assessment} assessment has \
      {n} factors"
  let a := cert.assessed.toList
  let t := cert.thresholds.toList
  for x in a, i in [0:n] do
    unless x ≤ nasaMaxLevel do throw s!"assessed[{i}]: {x} is not a level (0 to 4)"
  for x in t, i in [0:n] do
    unless x ≤ nasaMaxLevel do throw s!"thresholds[{i}]: {x} is not a level (0 to 4)"
  for e in cert.evidence do
    unless 1 ≤ e.factor ∧ e.factor ≤ n do
      throw s!"evidence: factor {e.factor} is not 1 to {n}"
  if hok : NasaCheck n a t then
    pure ⟨cert.assessment, cert.application, n, a, t, cert.evidence.size, hok⟩
  else
    let gaps := ((a.zip t).zip names).filterMap fun ((x, y), name) =>
      if nasaGap x y = 0 then none
      else some s!"{name} {x} < {y} (gap {nasaGap x y})"
    throw s!"thresholds not reached (NASA-STD-7009B, 4.3.8 and [M&S 43e]): \
      {"; ".intercalate gaps}"

/-- `verifyNasaCredibility` of a certificate's JSON value. -/
def verifyNasaCredibilityOfJson (j : Json) : Except String VerifiedNasaCredibility := do
  let cert ← fromJson? (α := NasaCredibilityLit) j
  verifyNasaCredibility cert

/-- Parse a JSON string and `verifyNasaCredibility` it. -/
def verifyNasaCredibilityJson (s : String) : Except String VerifiedNasaCredibility := do
  let j ← Json.parse s
  verifyNasaCredibilityOfJson j

/-! ### Risk-informed credibility (FDA 2023 guidance) -/

/-- The rule of the `risk-informed-credibility` kind: the FDA guidance *Assessing the Credibility
of Computational Modeling and Simulation in Medical Device Submissions* (United States, 17
November 2023). -/
def fda2023Rule : String := "fda-2023-cmns-credibility"

/-- A credibility factor in JSON. -/
structure RiskFactorLit where
  /-- Its name (for example an ASME V&V 40 factor). -/
  name : String
  /-- Number of levels of its gradation (Step 5.2). -/
  levels : Nat
  /-- The level commensurate with model risk, set by the project. -/
  commensurate : Nat
  /-- The credibility goal (prospective activities). -/
  goal : Option Nat := none
  /-- The assessed level (performed activities). -/
  assessed : Option Nat := none
  /-- Why the activities are sufficient, when below the commensurate level. -/
  rationale : Option String := none
  /-- What supports the level: certificates, reports. -/
  evidence : Option (Array String) := none
  deriving FromJson, ToJson, Repr

/-- Raw (untrusted) `risk-informed-credibility` certificate. -/
structure RiskCredibilityLit where
  /-- Must be `"risk-informed-credibility"`. -/
  kind : String
  /-- Must be `"fda-2023-cmns-credibility"`. -/
  rule : String
  /-- The model and the question of interest. -/
  application : String
  /-- The context of use. -/
  contextOfUse : Option String := none
  /-- `"low"`, `"medium"` or `"high"`. -/
  modelInfluence : String
  /-- `"low"`, `"medium"` or `"high"`. -/
  decisionConsequence : String
  /-- The claimed model risk: `"low"`, `"low-medium"`, `"medium"`, `"medium-high"`, `"high"`. -/
  modelRisk : String
  /-- The project's own grid (rows influence, columns consequence, levels 0 to 4), if not the
  one of Figure 2. -/
  riskGrid : Option (Array (Array Nat)) := none
  /-- The credibility factors. -/
  factors : Array RiskFactorLit
  deriving FromJson, ToJson, Repr

/-- A verified `risk-informed-credibility` certificate. -/
structure VerifiedRiskCredibility where
  /-- The application. -/
  application : String
  /-- The risk grid used. -/
  grid : List (List Nat)
  /-- Whether it is the project's own. -/
  custom : Bool
  /-- Model influence, 0 to 2. -/
  influence : Fin 3
  /-- Decision consequence, 0 to 2. -/
  consequence : Fin 3
  /-- The model risk, 0 to 4. -/
  risk : Nat
  /-- The factors, with their names. -/
  factors : List (String × Factor)
  /-- Number of evidence references. -/
  evidence : Nat
  /-- **Proof** that the grid of Figure 2 is used unless a custom grid is declared. -/
  hGrid : custom = false → grid = fda2023Grid
  /-- **Proof** that the grid is monotone. -/
  hMono : GridMonotone grid
  /-- **Proof** that the claimed risk is that of the grid. -/
  hRisk : (grid.getD influence []).getD consequence 0 = risk
  /-- **Proof** that every factor passes. -/
  ok : ∀ f ∈ factors, FactorOk f.2

/-- Read a grade. -/
def readGrade (what s : String) : Except String (Fin 3) :=
  match s with
  | "low" => pure 0
  | "medium" => pure 1
  | "high" => pure 2
  | _ => throw s!"{what}: \"{s}\" is not \"low\", \"medium\" or \"high\""

/-- Validate a raw `risk-informed-credibility` certificate. -/
def verifyRiskCredibility (cert : RiskCredibilityLit) :
    Except String VerifiedRiskCredibility := do
  unless cert.kind = "risk-informed-credibility" do
    throw s!"kind: expected \"risk-informed-credibility\", got \"{cert.kind}\""
  unless cert.rule = fda2023Rule do
    throw s!"rule: \"{cert.rule}\" is unknown; the known rule is \"{fda2023Rule}\""
  let i ← readGrade "modelInfluence" cert.modelInfluence
  let j ← readGrade "decisionConsequence" cert.decisionConsequence
  let custom := cert.riskGrid.isSome
  let grid := match cert.riskGrid with
    | some g => g.toList.map Array.toList
    | none => fda2023Grid
  unless decide (GridMonotone grid) do
    throw "riskGrid: must be 3 × 3, levels 0 to 4, and never lower the risk when the influence \
      or the consequence grows"
  let risk := (grid.getD i []).getD j 0
  unless cert.modelRisk = riskName risk do
    throw s!"modelRisk: influence {gradeName i} and consequence {gradeName j} give \
      {riskName risk} ({if custom then "the project's grid" else "FDA 2023, Figure 2"}), \
      \"{cert.modelRisk}\" claimed"
  if cert.factors.isEmpty then throw "factors: none given"
  let mut fs : List (String × Factor) := []
  let mut nev := 0
  for f in cert.factors do
    let hasR := match f.rationale with
      | some r => !r.trimAscii.isEmpty
      | none => false
    let fac : Factor := ⟨f.levels, f.commensurate, f.goal, f.assessed, hasR⟩
    unless decide (FactorOk fac) do
      unless 1 ≤ f.commensurate ∧ f.commensurate ≤ f.levels do
        throw s!"{f.name}: commensurate level {f.commensurate} is not 1 to {f.levels}"
      if f.goal.isNone && f.assessed.isNone then
        throw s!"{f.name}: neither a goal nor an assessed level"
      if let some g := f.goal then
        unless 1 ≤ g ∧ g ≤ f.levels do throw s!"{f.name}: goal {g} is not 1 to {f.levels}"
        if g < f.commensurate then
          throw s!"{f.name}: goal {g} is below the level {f.commensurate} commensurate with \
            model risk ({riskName risk}) and no rationale is given (FDA 2023, Step 5.3)"
      if let some a := f.assessed then
        unless 1 ≤ a ∧ a ≤ f.levels do
          throw s!"{f.name}: assessed level {a} is not 1 to {f.levels}"
        if let some g := f.goal then
          if a < g then throw s!"{f.name}: assessed level {a} is below the goal {g}"
        throw s!"{f.name}: assessed level {a} is below the level {f.commensurate} commensurate \
          with model risk ({riskName risk}) and no justification is given (FDA 2023, Step 5.3)"
      throw s!"{f.name}: internal"
    fs := fs ++ [(f.name, fac)]
    nev := nev + (f.evidence.getD #[]).size
  if hG : custom = false → grid = fda2023Grid then
    if hM : GridMonotone grid then
      if h : ∀ f ∈ fs, FactorOk f.2 then
        pure ⟨cert.application, grid, custom, i, j, risk, fs, nev, hG, hM, rfl, h⟩
      else throw "internal: factors"
    else throw "internal: grid"
  else throw "internal: grid"

/-- `verifyRiskCredibility` of a certificate's JSON value. -/
def verifyRiskCredibilityOfJson (j : Json) : Except String VerifiedRiskCredibility := do
  let cert ← fromJson? (α := RiskCredibilityLit) j
  verifyRiskCredibility cert

/-- Parse a JSON string and `verifyRiskCredibility` it. -/
def verifyRiskCredibilityJson (s : String) : Except String VerifiedRiskCredibility := do
  let j ← Json.parse s
  verifyRiskCredibilityOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CoreCredibility

open Englib.Run Englib.Cert

/-- Checks `pcmm` certificates. -/
def checkPcmm : KindCheck := .json fun j => do
  let V ← verifyPcmmOfJson j
  let scores := ", ".intercalate (V.a.map showShort)
  pure ("meets",
    s!"  ({V.application}: assessed [{scores}], {V.evidence} evidence references; ",
    ["the scores are the assessors' judgements against the descriptors of SAND2007-5948, \
        Table 3 (the checker trusts them)",
      "the evidence listed is checked separately (check each certificate referenced)",
      "maturity of the process is not accuracy of the predictions (SAND2007-5948, \
        Section 4.1)"])

/-- Checks `nasa-credibility` certificates. -/
def checkNasaCredibility : KindCheck := .json fun j => do
  let V ← verifyNasaCredibilityOfJson j
  let levels := ", ".intercalate (V.a.map toString)
  pure ("meets",
    s!"  ({V.application}: {V.assessment} assessment, levels [{levels}], {V.evidence} evidence \
      references; ",
    ["the levels are the assessors' judgements against the level definitions of Appendix E \
        (the checker trusts them)",
      "the thresholds are the project's ([M&S 43e]); the standard sets none",
      "the factors are not combined into one score (Appendix E.2); the evidence listed is \
        checked separately"])

/-- Checks `risk-informed-credibility` certificates. -/
def checkRiskCredibility : KindCheck := .json fun j => do
  let V ← verifyRiskCredibilityOfJson j
  let below := V.factors.filter fun f =>
    (f.2.goal.any (· < f.2.commensurate)) || (f.2.assessed.any (· < f.2.commensurate))
  pure ("consistent",
    s!"  ({V.application}: model risk {Credibility.riskName V.risk} from influence \
      {Credibility.gradeName V.influence} and consequence {Credibility.gradeName V.consequence} \
      ({if V.custom then "the project's grid" else "FDA 2023, Figure 2"}); {V.factors.length} \
      factors, {below.length} below the commensurate level with a rationale; {V.evidence} \
      evidence references; ",
    ["the grades, gradations and levels are the assessors' judgements (the checker trusts them)",
      "a rationale is required, not judged: whether it is sufficient is for the reviewer",
      "the rule is FDA guidance (United States, nonbinding); Figure 2 transcribed, not reviewed",
      "the evidence listed is checked separately (check each certificate referenced)"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "pcmm", check := checkPcmm },
  { kind := "nasa-credibility", check := checkNasaCredibility },
  { kind := "risk-informed-credibility", check := checkRiskCredibility }]

end Englib.Cert.Kinds.CoreCredibility
