/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Compliance
public import Englib.Cert.Core.Formula.Robust

/-!
# Certificates: checks of a design code, with the text cited

```json
{ "kind": "design-code",
  "rule": { "issuer": "...", "identifier": "...", "edition": "...",
            "jurisdiction": "US", "force": "binding" },
  "inputs": [ {"name": "wall thickness", "lo": {...}, "hi": {...}}, ... ],
  "checks": [ { "name": "...", "clause": "...", "demand": <formula>, "capacity": <formula> },
              ... ] }
```

A design code (a law, a regulation, a standard) asks that some demand stays at most some
capacity: a pressure at most the design pressure, a stress at most the allowed stress. The
certificate gives the code's exact reference and, for each check, the clause and both formulas
(written as for `robust`), with the inputs and their ranges. The jurisdiction is an ISO 3166
country code, `"EU"`, or `"none"` (a standard has no legal force by itself).

The checker proves, with exact fractions, that **for every value of the inputs in their ranges,
every demand is at most its capacity**, and builds the corresponding `Rule`
(`Englib.Core.Compliance`), so the result is a compliance claim.

**What it does not prove**: that the formulas and constants are a faithful copy of the cited
clauses, that the code is in force and applies to the case, or that the input ranges cover the
real case. Englib does not ship the texts of codes and never writes their rules from memory: the
person who writes the certificate copies them from the official text, and a qualified person must
review that copy. The verdict always says so.

## Main definitions

* `Cert.DesignCodeLit`, `Cert.VerifiedDesignCode`, `Cert.VerifiedDesignCode.rule`,
  `Cert.verifyDesignCodeJson`.

## Main statements

* `Cert.VerifiedDesignCode.complies`: **every case with inputs in their ranges complies with the
  rule as transcribed**.

## Tags

certificate, JSON, design code, compliance, regulation, standard
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- The reference of the code, as written in the certificate. -/
structure RuleRefLit where
  /-- Who issued it. -/
  issuer : String
  /-- Its identifier. -/
  identifier : String
  /-- Edition, version or consolidation date. -/
  edition : String
  /-- ISO 3166 code, `"EU"`, or `"none"`. -/
  jurisdiction : String
  /-- `"binding"`, `"recommendation"` or `"standard"`. -/
  force : String
  deriving FromJson, ToJson

/-- One check: `demand ≤ capacity`. -/
structure DesignCheckLit where
  /-- Name (for messages). -/
  name : String
  /-- The clause it comes from. -/
  clause : String
  /-- The demand (JSON formula). -/
  demand : Json
  /-- The capacity (JSON formula). -/
  capacity : Json
  deriving FromJson, ToJson

/-- Raw (untrusted) certificate. -/
structure DesignCodeLit where
  /-- Must be `"design-code"`. -/
  kind : String
  /-- The code. -/
  rule : RuleRefLit
  /-- Inputs and their ranges. -/
  inputs : Array InputLit
  /-- The checks. -/
  checks : Array DesignCheckLit
  /-- How many times the ranges may be cut in two (default 12). -/
  split : Option Nat := none
  deriving FromJson, ToJson

/-- A checked `demand ≤ capacity`. -/
structure DesignCheck (box : Array (Interval ℚ)) where
  /-- Name. -/
  name : String
  /-- Clause. -/
  clause : String
  /-- The demand. -/
  demand : Formula
  /-- The capacity. -/
  capacity : Formula
  /-- The robust check of `capacity − demand ≥ 0`. -/
  V : VerifiedRobust
  /-- **Proof**: it checks `capacity − demand`. -/
  hf : V.f = .sub capacity demand
  /-- **Proof**: on the inputs' ranges. -/
  hbox : V.box = box
  /-- **Proof**: with the lower limit 0. -/
  hlow : V.low = some 0

/-- **For every input in range, the demand is at most the capacity.** -/
theorem DesignCheck.holds {box : Array (Interval ℚ)} (c : DesignCheck box) {x : ℕ → ℝ}
    (hx : Formula.InBox box x) : c.demand.eval x ≤ c.capacity.eval x := by
  have := (c.V.holds (by rw [c.hbox]; exact hx)).1 0 (by rw [c.hlow]; rfl)
  rw [c.hf] at this
  simp only [Formula.eval, Rat.cast_zero] at this
  linarith

/-- A checked certificate. -/
structure VerifiedDesignCode where
  /-- The code (the clause is filled in for each check). -/
  ref : RuleRef
  /-- Ranges of the inputs. -/
  box : Array (Interval ℚ)
  /-- Names of the inputs. -/
  names : Array String
  /-- The checks. -/
  checks : List (DesignCheck box)

/-- The rule as transcribed: one requirement per check, on the cases with inputs in range. -/
noncomputable def VerifiedDesignCode.rule (V : VerifiedDesignCode) : Rule (ℕ → ℝ) :=
  ⟨V.checks.map fun c => ⟨{ V.ref with clause := c.clause }, Formula.InBox V.box,
    fun x => c.demand.eval x ≤ c.capacity.eval x⟩⟩

/-- **Every case with inputs in their ranges complies with the rule as transcribed.** This says
nothing about whether the transcription is faithful, or whether the rule applies. -/
theorem VerifiedDesignCode.complies (V : VerifiedDesignCode) (x : ℕ → ℝ) :
    V.rule.Complies x := by
  intro r hr ha
  simp only [VerifiedDesignCode.rule, List.mem_map] at hr
  obtain ⟨c, -, rfl⟩ := hr
  exact c.holds ha

/-- Read a jurisdiction: an ISO 3166 code, `"EU"` or `"none"`. -/
def parseJurisdiction (s : String) : Except String Jurisdiction :=
  if s = "EU" then pure .europeanUnion
  else if s = "none" then pure .none
  else match Country.parse? s with
    | some c => pure (.country c)
    | none => throw s!"rule.jurisdiction: \"{s}\" is not an ISO 3166 code, \"EU\" or \"none\""

/-- Read a legal force. -/
def parseForce (s : String) : Except String LegalForce :=
  if s = "binding" then pure .binding
  else if s = "recommendation" then pure .recommendation
  else if s = "standard" then pure .standard
  else throw s!"rule.force: expected \"binding\", \"recommendation\" or \"standard\", got \"{s}\""

/-- Check one `demand ≤ capacity` with the robust checker. -/
def verifyDesignCheck (box : Array (Interval ℚ)) (depth : ℕ) (c : DesignCheckLit) :
    Except String (DesignCheck box) := do
  let dem ← parseFormula c.demand
  let cap ← parseFormula c.capacity
  let f := Formula.sub cap dem
  let I := Formula.enclose box f
  if h : (Formula.checkPinned f (some 0) none depth box ||
      Formula.checkSplitMV f (some 0) none depth box) = true then
    pure ⟨c.name, c.clause, dem, cap, ⟨f, box, some 0, none, depth, I, h⟩, rfl, rfl, rfl⟩
  else
    match I with
    | none => throw s!"check \"{c.name}\": a formula cannot be computed on the input ranges \
        (an input is missing, a divisor range contains 0, or a function is used outside its \
        domain)"
    | some I => throw s!"check \"{c.name}\" ({c.clause}): capacity minus demand ranges over \
        [{showDec I.lo 6}, {showDecUp I.hi 6}], so the demand may exceed the capacity"

/-- Validate a raw `design-code` certificate. -/
def verifyDesignCode (c : DesignCodeLit) : Except String VerifiedDesignCode := do
  unless c.kind = "design-code" do throw s!"kind: expected \"design-code\", got \"{c.kind}\""
  for x in [c.rule.issuer, c.rule.identifier, c.rule.edition] do
    if x.trimAscii.isEmpty then throw "rule: issuer, identifier and edition are all needed"
  let j ← parseJurisdiction c.rule.jurisdiction
  let force ← parseForce c.rule.force
  for inp in c.inputs, k in [0:c.inputs.size] do
    checkVector s!"inputs[{k}]" #[inp.lo, inp.hi] 2
    unless decide (inp.lo.toRat ≤ inp.hi.toRat) do throw s!"input {inp.name}: lo is above hi"
  if c.checks.isEmpty then throw "checks: give at least one"
  let depth := c.split.getD 12
  if maxSplit < depth then throw s!"split: at most {maxSplit}"
  let box : Array (Interval ℚ) := c.inputs.map fun inp => ⟨inp.lo.toRat, inp.hi.toRat⟩
  let mut checks : List (DesignCheck box) := []
  for ch in c.checks do
    if ch.clause.trimAscii.isEmpty then throw s!"check \"{ch.name}\": the clause is needed"
    checks := checks ++ [← verifyDesignCheck box depth ch]
  pure ⟨⟨c.rule.issuer, c.rule.identifier, c.rule.edition, "", j, force⟩, box,
    c.inputs.map (·.name), checks⟩

/-- Parse a JSON string and `verifyDesignCode` it. -/
def verifyDesignCodeJson (s : String) : Except String VerifiedDesignCode := do
  let j ← Json.parse s
  let c ← fromJson? (α := DesignCodeLit) j
  verifyDesignCode c

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CoreDesignCode

open Englib.Run Englib.Cert

/-- Checks `design-code` certificates. -/
def checkDesignCode : KindCheck := .simple fun contents => do
  let V ← verifyDesignCodeJson contents
  let clauses := V.checks.map fun c => s!"{c.name} ({c.clause})"
  pure ("complies-as-transcribed",
    s!"  ({V.checks.length} checks of {V.ref.identifier}, {V.ref.edition}, hold for every \
      input in range: {", ".intercalate clauses}); ",
    [s!"NEEDS REVIEW: the formulas and constants are a faithful copy of the cited clauses of \
        {V.ref.identifier} (Englib does not check this)",
      "the text is in force for this case, place and date, and its scope covers the case",
      "the input ranges cover the real case (materials, dimensions, loads)"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "design-code", check := checkDesignCode }]

end Englib.Cert.Kinds.CoreDesignCode
