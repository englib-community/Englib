/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Core.Optimization.LinearRange.Defs
public import Std.Data.HashMap.Basic

/-!
# Linear range certificates (JSON)

A `linear-range` certificate: `unknowns` with their names, `rows` that limit linear expressions of
them (a measure with its tolerance, an equality between two thicknesses), a `point` that meets
every row, and `ranges`: for an expression, a lower and an upper bound with the multipliers of the
rows that prove them. The claim: wherever the rows used are met, the expression is in the range.

```json
{ "kind": "linear-range", "unknowns": ["a", "b"],
  "rows": [ { "name": "a", "terms": [[0, 1]], "low": 995, "high": 1005 },
            { "name": "b", "terms": [[1, 1]], "low": 1995, "high": 2005 },
            { "name": "overall", "terms": [[0, 1], [1, 1]], "low": 2990, "high": 3000 } ],
  "point": [1000, 1998],
  "ranges": [ { "row": "overall", "low": 2990, "lowFrom": [[0, 1], [1, 1]],
                "high": 3010, "highFrom": [[0, 1], [1, 1]] } ] }
```

A range for a `row` is proved without that row: it is what the other rows force, and the checker
reports the smallest mistake in that measure that is certain to conflict with them. A range for
an expression `of` may use every row.

## Main definitions

* `Cert.LinearRangeLit`, `Cert.VerifiedLinearRange`, `Cert.verifyLinearRangeJson`.

## Main statements

In `Englib.Cert.Core.Optimization.LinearRange.Meaning`:

* `Cert.VerifiedLinearRange.sound`: **wherever the rows other than the measure left out are met,
  the expression is within its range**.

## Implementation notes

One pass over the rows for the point, and for each bound a sum of the rows it uses.

## Tags

certificate, JSON, linear programming, measurement, survey, tolerance, blunder detection
-/

@[expose] public section

open Englib.Run Englib.LinearRange

namespace Englib.Cert

/-- One limit of the certificate. -/
structure LinearRowLit where
  /-- The name of the measure or condition, used in messages. -/
  name : String
  /-- The expression, as `[unknown, coefficient]`. -/
  terms : Array (Nat × RatLit)
  /-- The least value it may take. -/
  low : Option RatLit := none
  /-- The greatest value it may take. -/
  high : Option RatLit := none
  deriving FromJson, ToJson, Repr

/-- One claimed range. -/
structure LinearRangeClaimLit where
  /-- The name of a row: the range of its expression as forced by the other rows. -/
  row : Option String := none
  /-- Or an expression, as `[unknown, coefficient]`: its range as forced by all the rows. -/
  of : Option (Array (Nat × RatLit)) := none
  /-- The lower bound. -/
  low : Option RatLit := none
  /-- The multipliers that prove it, as `[row, multiplier]`. -/
  lowFrom : Option (Array (Nat × RatLit)) := none
  /-- The upper bound. -/
  high : Option RatLit := none
  /-- The multipliers that prove it. -/
  highFrom : Option (Array (Nat × RatLit)) := none
  deriving FromJson, ToJson, Repr

/-- Raw (untrusted) certificate. -/
structure LinearRangeLit where
  /-- Must be `"linear-range"`. -/
  kind : String
  /-- The names of the unknowns. -/
  unknowns : Array String
  /-- The limits. -/
  rows : Array LinearRowLit
  /-- A value of every unknown that meets every row. -/
  point : Array RatLit
  /-- The claimed ranges. -/
  ranges : Array LinearRangeClaimLit
  deriving FromJson, ToJson, Repr

/-- A claimed range. -/
structure LinearRangeClaim where
  /-- What the range is of, in words. -/
  label : String
  /-- The expression. -/
  target : Terms
  /-- The row whose range this is, which the multipliers may not use. -/
  without : Option Nat
  /-- The lower bound with its multipliers. -/
  low : Option (Rat × List (Nat × Rat))
  /-- The upper bound with its multipliers. -/
  high : Option (Rat × List (Nat × Rat))

/-- Whether the multipliers avoid the row left out. -/
def LinearRangeClaim.avoids (c : LinearRangeClaim) (l : List (Nat × Rat)) : Bool :=
  l.all fun p => c.without != some p.1

/-- Whether the claimed bounds are proved: the upper bound of `c·x` is the lower bound of
`(−c)·x`. -/
def LinearRangeClaim.ok (rows : Array Row) (c : LinearRangeClaim) : Bool :=
  (match c.low with
    | some (b, l) => c.avoids l && atLeast rows c.target l b
    | none => true) &&
  (match c.high with
    | some (b, l) => c.avoids l && atLeast rows (negate c.target) (negate l) (-b)
    | none => true)

/-- Whether `x` meets every row. -/
def meetsAll (rows : Array Row) (x : Nat → Rat) : Bool :=
  rows.all fun r => r.admits (value x r.terms)

/-- A verified `linear-range` certificate. -/
structure VerifiedLinearRange where
  /-- The limits. -/
  rows : Array Row
  /-- Their names. -/
  names : Array String
  /-- A point that meets them. -/
  point : Array Rat
  /-- The claimed ranges. -/
  claims : List LinearRangeClaim
  /-- **Proof**: the point meets every row: the rows do not conflict. -/
  consistent : meetsAll rows (fun j => point.getD j 0) = true
  /-- **Proof**: every claimed bound is proved by its multipliers. -/
  valid : ∀ c ∈ claims, c.ok rows = true

/-- The terms of a certificate, with every index below `n`; `noun` says what the indices count. -/
def linearTerms (what : String) (n : Nat) (a : Array (Nat × RatLit)) (noun : String := "unknown") :
    Except String Terms := do
  a.toList.mapM fun (j, q) => do
    unless j < n do throw s!"{what}: there is no {noun} {j}"
    if q.den == 0 then throw s!"{what}: zero denominator"
    pure (j, q.toRat)

/-- A limit of a certificate. -/
def linearSide (what : String) (q : Option RatLit) : Except String (Option Rat) := do
  match q with
  | none => pure none
  | some q =>
    if q.den == 0 then throw s!"{what}: zero denominator"
    pure (some q.toRat)

/-- One claimed bound with its multipliers. -/
def linearBound (what : String) (names : Array String) (bound : Option RatLit)
    («from» : Option (Array (Nat × RatLit))) :
    Except String (Option (Rat × List (Nat × Rat))) := do
  match bound, «from» with
  | none, none => pure none
  | some b, some m =>
    if b.den == 0 then throw s!"{what}: zero denominator"
    let l ← linearTerms what names.size m "row"
    pure (some (b.toRat, l))
  | _, _ => throw s!"{what}: a bound and its multipliers go together"

/-- The names of the rows that multipliers use, for messages. -/
def linearUsed (names : Array String) (l : List (Nat × Rat)) : String :=
  ", ".intercalate ((l.take 6).map fun p => s!"\"{names.getD p.1 "?"}\"") ++
    (if 6 < l.length then ", …" else "")

/-- Why the claimed bounds of `c` are not proved. -/
def LinearRangeClaim.reason (names : Array String) (rows : Array Row) (c : LinearRangeClaim) :
    String :=
  let side (word : String) (b : Rat) (l : List (Nat × Rat)) (neg : Bool) : Option String :=
    let target := if neg then negate c.target else c.target
    let used := if neg then negate l else l
    let b' := if neg then -b else b
    if !c.avoids l then some s!"{c.label}: the {word} bound uses the measure it leaves out"
    else if atLeast rows target used b' then none
    else match combine rows used with
      | none => some s!"{c.label}: the {word} bound uses a row that does not exist or has no \
          limit on that side (rows {linearUsed names l})"
      | some (ts, s) =>
        if cancels (ts ++ negate target) then
          some s!"{c.label}: the rows {linearUsed names l} show the {word} bound \
            {showShort (if neg then -s else s)}, not {showShort b}"
        else some s!"{c.label}: the rows {linearUsed names l} do not add up to the expression"
  let low := c.low.bind fun (b, l) => side "lower" b l false
  let high := c.high.bind fun (b, l) => side "upper" b l true
  (low.or high).getD s!"{c.label}: not proved"

/-- Validate a raw `linear-range` certificate. -/
def verifyLinearRange (c : LinearRangeLit) : Except String VerifiedLinearRange := do
  unless c.kind = "linear-range" do
    throw s!"kind: expected \"linear-range\", got \"{c.kind}\""
  let n := c.unknowns.size
  checkVector "point" c.point n
  let names := c.rows.map (·.name)
  let mut index : Std.HashMap String Nat := {}
  for i in [0:names.size] do
    let name := names.getD i ""
    if index.contains name then throw s!"rows: two rows are named \"{name}\""
    index := index.insert name i
  let rows ← c.rows.mapM fun r => do
    let what := s!"row \"{r.name}\""
    let terms ← linearTerms what n r.terms
    let low ← linearSide what r.low
    let high ← linearSide what r.high
    if let (some l, some h) := (low, high) then
      if h < l then throw s!"{what}: low is above high"
    pure ({ terms, low, high } : Row)
  let point := c.point.map RatLit.toRat
  let x := fun j => point.getD j 0
  if hm : meetsAll rows x = true then
    let claims ← c.ranges.toList.mapM fun q => do
      let (label, target, without) ← match q.row, q.of with
        | some name, none =>
          match index[name]? with
          | some i =>
            pure (s!"\"{name}\" from the other measures",
              (rows[i]?.map (·.terms)).getD [], some i)
          | none => throw s!"ranges: there is no row named \"{name}\""
        | none, some t => do
          let target ← linearTerms "ranges" n t
          let label := " + ".intercalate ((target.take 4).map fun p =>
            s!"{showShort p.2} {c.unknowns.getD p.1 "?"}")
          pure (label, target, none)
        | _, _ => throw "ranges: give either \"row\" or \"of\""
      let low ← linearBound label names q.low q.lowFrom
      let high ← linearBound label names q.high q.highFrom
      if low.isNone && high.isNone then throw s!"{label}: no bound is claimed"
      pure ({ label, target, without, low, high } : LinearRangeClaim)
    if claims.isEmpty then throw "ranges: nothing is claimed"
    if h : claims.all (·.ok rows) = true then
      pure ⟨rows, names, point, claims, hm, List.all_eq_true.mp h⟩
    else
      let reasons := (claims.filter fun q => !q.ok rows).take 3
      throw ("; ".intercalate (reasons.map (·.reason names rows)))
  else
    let bad := ((List.range rows.size).filterMap fun i =>
      match rows[i]? with
      | some r =>
        let v := value x r.terms
        if r.admits v then none else some s!"\"{names.getD i "?"}\" (value {showShort v})"
      | none => none)
    throw s!"point: {bad.length} of {rows.size} rows are not met, first \
      {", ".intercalate (bad.take 5)}: give a point that meets every row, or the rows conflict"

/-- `verifyLinearRange` of a certificate's JSON value. -/
def verifyLinearRangeOfJson (j : Json) : Except String VerifiedLinearRange := do
  let c ← fromJson? (α := LinearRangeLit) j
  verifyLinearRange c

/-- Parse a JSON string and `verifyLinearRange` it. -/
def verifyLinearRangeJson (s : String) : Except String VerifiedLinearRange := do
  let j ← Json.parse s
  verifyLinearRangeOfJson j

/-- What one proved claim says: its range, and for a measure left out, the smallest mistake in it
that is certain to show. -/
def LinearRangeClaim.describe (rows : Array Row) (c : LinearRangeClaim) : String :=
  match c.low, c.high with
  | some (l, _), some (h, _) =>
    let detect := match c.without.bind (rows[·]?) with
      | some r =>
        match r.low, r.high with
        | some a, some b =>
          s!", a mistake in it above {showShort (h - l + (b - a))} is certain to show"
        | _, _ => ""
      | none => ""
    s!"{c.label} in [{showShort l}, {showShort h}]{detect}"
  | some (l, _), none => s!"{c.label} at least {showShort l}"
  | none, some (h, _) => s!"{c.label} at most {showShort h}"
  | none, none => c.label

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CoreOptimizationLinearRange

open Englib.Run Englib.Cert

/-- Checks `linear-range` certificates. -/
def checkLinearRange : KindCheck := .json fun j => do
  let V ← verifyLinearRangeOfJson j
  let shown := (V.claims.take 3).map (·.describe V.rows)
  let more := if 3 < V.claims.length then s!"; and {V.claims.length - 3} more" else ""
  pure ("range-bounded",
    s!"  ({"; ".intercalate shown}{more}; {V.rows.size} rows, consistent; ",
    ["every row used is right: each measure is within its stated limits, and each assumption \
       holds (a mistake in the other rows moves the range)",
      "the linear rows describe the object: distances that need angles or squares are not linear"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "linear-range", check := checkLinearRange }]

end Englib.Cert.Kinds.CoreOptimizationLinearRange
