/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Core.Credibility

/-!
# Simulation maturity certificates (JSON)

A `pcmm` certificate records the maturity assessment of a simulation effort for an application,
with the predictive capability maturity model (`Englib.Core.Credibility`; Oberkampf and Roy
2010, Section 15.2): six scores from 0 to 3 in tenths, the project's six required scores, and
the evidence behind each score (references, for example to other certificates). The claim: every
element meets its requirement.

```json
{ "kind": "pcmm", "rule": "oberkampf-roy-2010-section-15.2", "application": "...",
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

## Main definitions

* `Cert.PcmmLit`, `Cert.VerifiedPcmm`, `Cert.verifyPcmmJson`.
* `Cert.NasaCredibilityLit`, `Cert.VerifiedNasaCredibility`, `Cert.verifyNasaCredibilityJson`.

## Main statements

* `Cert.VerifiedPcmm.meets`: **every element is green: its assessment meets its requirement**.
* `Cert.VerifiedNasaCredibility.meets`: **every factor reaches its threshold**.

## Tags

certificate, JSON, PCMM, credibility, maturity model, NASA-STD-7009B
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

open Englib.Credibility

/-- The rule of the `pcmm` kind. -/
def pcmmRule : String := "oberkampf-roy-2010-section-15.2"

/-- The six elements of the PCMM, in order (Oberkampf and Roy 2010, Table 15.1). -/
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
  /-- Must be `"oberkampf-roy-2010-section-15.2"`. -/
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
def PcmmCheck (a r : List ℚ) : Prop :=
  a.length = 6 ∧ r.length = 6 ∧ (∀ s ∈ a, InScale s) ∧ (∀ s ∈ r, InScale s) ∧
    ∀ p ∈ a.zip r, colour p.1 p.2 = .green

instance (a r : List ℚ) : Decidable (PcmmCheck a r) := by unfold PcmmCheck; infer_instance

/-- A verified `pcmm` certificate. -/
structure VerifiedPcmm where
  /-- The application. -/
  application : String
  /-- Assessed scores. -/
  a : List ℚ
  /-- Required scores. -/
  r : List ℚ
  /-- Number of evidence references. -/
  evidence : ℕ
  /-- **Proof** of the check. -/
  ok : PcmmCheck a r

/-- **Every element meets its requirement.** -/
theorem VerifiedPcmm.meets (V : VerifiedPcmm) : ∀ p ∈ V.a.zip V.r, p.2 ≤ p.1 :=
  fun p hp => (colour_green_iff p.1 p.2).1 (V.ok.2.2.2.2 p hp)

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
    throw s!"requirements not met (Oberkampf and Roy 2010, Table 15.4): {"; ".intercalate short}"

/-- Parse a JSON string and `verifyPcmm` it. -/
def verifyPcmmJson (s : String) : Except String VerifiedPcmm := do
  let j ← Json.parse s
  let cert ← fromJson? (α := PcmmLit) j
  verifyPcmm cert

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
def NasaCheck (n : ℕ) (a t : List ℕ) : Prop :=
  a.length = n ∧ t.length = n ∧ (∀ x ∈ a, x ≤ nasaMaxLevel) ∧ (∀ x ∈ t, x ≤ nasaMaxLevel) ∧
    ∀ p ∈ a.zip t, nasaGap p.1 p.2 = 0

instance (n : ℕ) (a t : List ℕ) : Decidable (NasaCheck n a t) := by
  unfold NasaCheck; infer_instance

/-- A verified `nasa-credibility` certificate. -/
structure VerifiedNasaCredibility where
  /-- `"capability"` or `"results"`. -/
  assessment : String
  /-- The application. -/
  application : String
  /-- Number of factors. -/
  n : ℕ
  /-- Assessed levels. -/
  a : List ℕ
  /-- Thresholds. -/
  t : List ℕ
  /-- Number of evidence references. -/
  evidence : ℕ
  /-- **Proof** of the check. -/
  ok : NasaCheck n a t

/-- **Every factor reaches its threshold.** -/
theorem VerifiedNasaCredibility.meets (V : VerifiedNasaCredibility) :
    ∀ p ∈ V.a.zip V.t, p.2 ≤ p.1 :=
  fun p hp => (nasaGap_eq_zero_iff p.1 p.2).1 (V.ok.2.2.2.2 p hp)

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

/-- Parse a JSON string and `verifyNasaCredibility` it. -/
def verifyNasaCredibilityJson (s : String) : Except String VerifiedNasaCredibility := do
  let j ← Json.parse s
  let cert ← fromJson? (α := NasaCredibilityLit) j
  verifyNasaCredibility cert

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CoreCredibility

open Englib.Run Englib.Cert

/-- Checks `pcmm` certificates. -/
def checkPcmm : KindCheck := .simple fun contents => do
  let V ← verifyPcmmJson contents
  let scores := ", ".intercalate (V.a.map showShort)
  pure ("meets",
    s!"  ({V.application}: assessed [{scores}], {V.evidence} evidence references; ",
    ["the scores are the assessors' judgements against the descriptors of Table 15.3 \
        (the checker trusts them)",
      "the evidence listed is checked separately (check each certificate referenced)",
      "maturity of the process is not accuracy of the predictions (Section 15.2.2)"])

/-- Checks `nasa-credibility` certificates. -/
def checkNasaCredibility : KindCheck := .simple fun contents => do
  let V ← verifyNasaCredibilityJson contents
  let levels := ", ".intercalate (V.a.map toString)
  pure ("meets",
    s!"  ({V.application}: {V.assessment} assessment, levels [{levels}], {V.evidence} evidence \
      references; ",
    ["the levels are the assessors' judgements against the level definitions of Appendix E \
        (the checker trusts them)",
      "the thresholds are the project's ([M&S 43e]); the standard sets none",
      "the factors are not combined into one score (Appendix E.2); the evidence listed is \
        checked separately"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "pcmm", check := checkPcmm },
  { kind := "nasa-credibility", check := checkNasaCredibility }]

end Englib.Cert.Kinds.CoreCredibility
