/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Manufacturing.FeatureControl

/-!
# Feature-control certificates (JSON)

A `feature-control` certificate lists the feature control frames (GD&T) of a drawing and the
datums it defines, as exported from the drawing or the CAD model, together with the **rule set**
to check them against. The rule set is data with its sources; Englib does not transcribe any
standard. The checker proves that every frame obeys the rule set given.

```json
{ "kind": "feature-control",
  "rules": {"name": "GD&T datum rules (secondary sources)", "reviewed": false,
            "sources": ["…"],
            "symbols": [{"symbol": "flatness", "datum": "forbidden"},
                        {"symbol": "position", "datum": "required"}]},
  "datums": ["A", "B"],
  "frames": [{"id": "F1", "feature": "top face", "symbol": "flatness",
              "tolerance": {"num": 1, "den": 20}, "datums": []},
             {"id": "F2", "feature": "hole Ø8", "symbol": "position",
              "tolerance": {"num": 1, "den": 10}, "datums": ["A", "B"]}] }
```

`datum` is `required`, `forbidden` or `optional`. `maxDatums` (optional) limits the datums in
one frame. `reviewed` says whether someone checked the rule set against the standard; Englib
reports it, and never checks it.

## Main definitions

* `Cert.FeatureControlLit`, `Cert.VerifiedFeatureControl`, `Cert.verifyFeatureControlJson`.

## Main statements

* `Cert.VerifiedFeatureControl.frame_ok`.

## Tags

certificate, JSON, GD&T, feature control frame, datum, drawing rules
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- The datum rule of one symbol (untrusted). -/
structure SymbolRuleLit where
  /-- The symbol's name (`"flatness"`). -/
  symbol : String
  /-- `"required"`, `"forbidden"` or `"optional"`. -/
  datum : String
  /-- Whether the source states the rule or it is inferred (for the record only). -/
  basis : Option String := none
  deriving FromJson, ToJson, Inhabited

/-- A rule set, with where it comes from (untrusted). -/
structure RuleSetLit where
  /-- Its name. -/
  name : String
  /-- Where the rules come from (standards, books, courses, web pages). -/
  sources : Array String
  /-- Someone checked it against the standard (false if left out). -/
  reviewed : Option Bool := none
  /-- The most datums one frame may list (no limit if left out). -/
  maxDatums : Option Nat := none
  /-- The rule of each symbol. -/
  symbols : Array SymbolRuleLit
  deriving FromJson, ToJson

/-- A feature control frame (untrusted). -/
structure ControlFrameLit where
  /-- Its name on the drawing. -/
  id : String
  /-- The feature it controls (for messages). -/
  feature : Option String := none
  /-- The symbol's name. -/
  symbol : String
  /-- The tolerance value. -/
  tolerance : RatLit
  /-- The datums, in order (primary first). -/
  datums : Array String
  deriving FromJson, ToJson, Inhabited

/-- Raw (untrusted) certificate. -/
structure FeatureControlLit where
  /-- Must be `"feature-control"`. -/
  kind : String
  /-- Where the data came from, for the record only. -/
  source : Option String := none
  /-- The rule set. -/
  rules : RuleSetLit
  /-- The datum letters defined on the drawing. -/
  datums : Array String
  /-- The frames. -/
  frames : Array ControlFrameLit
  deriving FromJson, ToJson

/-- A checked certificate. -/
structure VerifiedFeatureControl where
  /-- The rule set. -/
  R : FCF.Rules
  /-- The drawing. -/
  D : FCF.Drawing
  /-- Its name, sources and review flag, for the report. -/
  ruleName : String
  /-- The sources of the rule set. -/
  sources : Array String
  /-- Someone checked the rule set against the standard (as the certificate says). -/
  reviewed : Bool
  /-- **Proof**: every frame obeys the rules. -/
  ok : D.ok R = true

/-- **Every frame obeys the rule set** given in the certificate. -/
theorem VerifiedFeatureControl.frame_ok (V : VerifiedFeatureControl) {f : FCF.Frame}
    (hf : f ∈ V.D.frames) :
    f.sym < V.R.nSym ∧ 0 < f.tol ∧ (∀ d ∈ f.datums, d < V.D.nDatum) ∧ f.datums.Nodup ∧
      f.datums.length ≤ V.R.maxDatums ∧ (V.R.use f.sym).ok f.datums = true :=
  FCF.Drawing.frame_ok V.ok hf

/-- The datum rule named `s`. -/
def datumUse? : String → Option FCF.DatumUse
  | "required" => some .required | "forbidden" => some .forbidden
  | "optional" => some .optional | _ => none

/-- Validate a raw `feature-control` certificate. -/
def verifyFeatureControl (c : FeatureControlLit) : Except String VerifiedFeatureControl := do
  unless c.kind = "feature-control" do
    throw s!"kind: expected \"feature-control\", got \"{c.kind}\""
  let syms := c.rules.symbols.map (·.symbol)
  let mut uses : Array FCF.DatumUse := #[]
  for r in c.rules.symbols, i in [0:syms.size] do
    if (syms.extract 0 i).contains r.symbol then
      throw s!"rules: the symbol {r.symbol} is listed twice"
    let some u := datumUse? r.datum
      | throw s!"rules, {r.symbol}: datum must be required, forbidden or optional"
    uses := uses.push u
  for d in c.datums, i in [0:c.datums.size] do
    if (c.datums.extract 0 i).contains d then throw s!"datums: {d} is defined twice"
  let R : FCF.Rules :=
    { nSym := syms.size, use := fun k => uses.getD k .optional,
      maxDatums := c.rules.maxDatums.getD c.datums.size }
  let frames ← c.frames.toList.mapM fun f => do
    let what := s!"frame {f.id}" ++ (f.feature.map (s!" ({·})")).getD ""
    checkVector s!"{what}: tolerance" #[f.tolerance] 1
    let some s := syms.idxOf? f.symbol
      | throw s!"{what}: the rule set \"{c.rules.name}\" has no symbol \"{f.symbol}\""
    let ds ← f.datums.toList.mapM fun d =>
      match c.datums.idxOf? d with
      | some k => pure k
      | none => throw s!"{what}: refers to datum {d}, which the drawing does not define"
    let fr : FCF.Frame := ⟨s, f.tolerance.toRat, ds⟩
    unless decide (0 < fr.tol) do throw s!"{what}: the tolerance must be above 0"
    unless decide ds.Nodup do throw s!"{what}: a datum is listed twice"
    unless decide (ds.length ≤ R.maxDatums) do
      throw s!"{what}: {ds.length} datums, but the rule set allows at most {R.maxDatums}"
    match R.use s with
    | .required =>
      if ds.isEmpty then
        throw s!"{what}: {f.symbol} needs a datum under the rule set \"{c.rules.name}\", \
          but the frame lists none"
    | .forbidden =>
      unless ds.isEmpty do
        throw s!"{what}: {f.symbol} takes no datum under the rule set \"{c.rules.name}\", \
          but the frame lists {f.datums.toList}"
    | .optional => pure ()
    pure fr
  let D : FCF.Drawing := ⟨c.datums.size, frames⟩
  if h : D.ok R = true then
    pure ⟨R, D, c.rules.name, c.rules.sources, c.rules.reviewed.getD false, h⟩
  else
    throw "the check failed"

/-- Parse a JSON string and `verifyFeatureControl` it. -/
def verifyFeatureControlJson (s : String) : Except String VerifiedFeatureControl := do
  let j ← Json.parse s
  let c ← fromJson? (α := FeatureControlLit) j
  verifyFeatureControl c

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.ManufacturingFeatureControl

open Englib.Run Englib.Cert

/-- Checks `feature-control` certificates. -/
def checkFeatureControl : KindCheck := .custom fun kind contents report => do
  match verifyFeatureControlJson contents with
  | .ok V =>
    let review := if V.reviewed then "the certificate says it was checked against the \
        standard; Englib did not check that" else "it is NOT checked against the standard"
    let evidence := ["the frames and datums were read correctly from the drawing (the \
        extraction step)",
      s!"the rule set \"{V.ruleName}\" comes from {V.sources.toList}; {review}",
      "the tolerance values, modifiers and datum construction are not checked"]
    report true [("kind", kind), ("verdict", "frames-follow-rules"),
      ("rules", toJson V.ruleName), ("evidenceNeeded", toJson evidence)]
      (s!"  ({V.D.frames.length} frames, {V.D.nDatum} datums: every frame follows the " ++
        s!"rule set; evidence still needed: {evidence})")
  | .error e =>
    report false [("kind", kind), ("error", e)] s!": {e}"

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "feature-control", check := checkFeatureControl }]

end Englib.Cert.Kinds.ManufacturingFeatureControl
