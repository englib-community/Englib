/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Chemical.Distillation.Defs

/-!
# Column certificates (JSON)

A `column` certificate claims that a distillation column has enough ideal stages.

```json
{ "kind": "column", "volatility": {}, "reflux": {}, "feed": {}, "top": {}, "share": {},
  "above": {}, "stages": {} }
```

## Main definitions

* `Cert.ColumnLit`, `Cert.VerifiedColumn`, `Cert.verifyColumnJson`.

## Main statements

* `Cert.VerifiedColumn.enough`: what is proved.

## Implementation notes

Two parts, constant flows (McCabe and Thiele). Real stages are less efficient.

## Tags

certificate, JSON, distillation
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure ColumnLit where
  /-- Must be `"column"`. -/
  kind : String
  /-- Relative volatility. -/
  volatility : RatLit
  /-- Reflux ratio. -/
  reflux : RatLit
  /-- Light part of the feed. -/
  feed : RatLit
  /-- Light part of the top product. -/
  top : RatLit
  /-- Share of the feed that leaves at the top. -/
  share : RatLit
  /-- Stages above the feed. -/
  above : Nat
  /-- Ideal stages. -/
  stages : Nat
  deriving FromJson, ToJson, Repr

/-- A verified column certificate. -/
structure VerifiedColumn where
  /-- The data. -/
  data : Distillation.Column
  /-- **Proof** of the check. -/
  ok : data.CheckQ

/-- Validate a raw `column` certificate. -/
def verifyColumn (c : ColumnLit) : Except String VerifiedColumn := do
  unless c.kind = "column" do throw s!"kind: expected \"column\", got \"{c.kind}\""
  checkVector "data" #[c.volatility, c.reflux, c.feed, c.top, c.share] 5
  let p : Distillation.Column := ⟨⟨c.volatility.toRat, c.reflux.toRat, c.feed.toRat, c.top.toRat,
    c.share.toRat, c.above⟩, c.stages⟩
  if h : p.CheckQ then pure ⟨p, h⟩
  else
    unless decide p.SoundQ do throw "data: a value is out of its meaning"
    unless decide p.PossibleQ do throw "this column cannot work (too little reflux?)"
    throw "not enough stages (or a wrong place for the feed)"

/-- `verifyColumn` of a certificate's JSON value. -/
def verifyColumnOfJson (j : Json) : Except String VerifiedColumn := do
  let c ← fromJson? (α := ColumnLit) j
  verifyColumn c

/-- Parse a JSON string and `verifyColumn` it. -/
def verifyColumnJson (s : String) : Except String VerifiedColumn := do
  let j ← Json.parse s
  verifyColumnOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.ChemicalDistillation

open Englib.Run Englib.Cert

/-- Checks `column` certificates. -/
def checkColumn : KindCheck := .custom fun kind contents report => do
  match verifyColumnJson contents with
  | .ok V =>
    let evidence :=
      ["volatility", "efficiency of real stages"]
    report true [("kind", kind), ("verdict", "enough-stages"),
      ("evidenceNeeded", toJson evidence)]
      (s!"  ({V.data.stages} ideal stages; " ++
        s!"evidence still needed: {evidence})")
  | .error e =>
    report false [("kind", kind), ("error", e)] s!": {e}"

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "column", check := checkColumn }]

end Englib.Cert.Kinds.ChemicalDistillation
