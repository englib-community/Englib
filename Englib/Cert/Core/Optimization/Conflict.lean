/-
Copyright (c) 2027 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.Optimization.LinearRange
public import Std.Data.HashSet.Basic

/-!
# Minimal conflict certificates (JSON)

A `minimal-conflict` certificate: `unknowns`, `rows` that limit linear expressions of them (as
for `linear-range`), optionally the names of those that are `assumptions`, and `conflicts`. Each
conflict gives multipliers of rows that add up to nothing with a positive limit, so that the rows
cannot all hold, and for each of these rows a point `without` it that meets the others, so that
none can be left out of the conflict. A `repair` names rows to drop and a point that meets all the
others.

```json
{ "kind": "minimal-conflict", "unknowns": ["a"],
  "rows": [ { "name": "first", "terms": [[0, 1]], "low": 995, "high": 1005 },
            { "name": "second", "terms": [[0, 1]], "low": 1010, "high": 1020 } ],
  "conflicts": [ { "using": [[1, 1], [0, -1]],
      "without": [ { "row": 1, "point": [[0, 1000]] }, { "row": 0, "point": [[0, 1015]] } ] } ],
  "repair": { "dropped": ["second"], "point": [[0, 1000]] } }
```

## Main definitions

* `Cert.MinimalConflictLit`, `Cert.VerifiedMinimalConflict`, `Cert.verifyMinimalConflictJson`.

## Main statements

In `Englib.Cert.Core.Optimization.Conflict.Meaning`:

* `Cert.VerifiedMinimalConflict.sound`: **the rows of each conflict cannot all hold, and they can
  once any one of them is left out**.

## Implementation notes

For a conflict of `k` rows the witnesses are checked against those rows only. Witnesses are
sparse: an unknown not listed is zero.

## Tags

certificate, JSON, infeasibility, conflict, diagnosis, survey
-/

@[expose] public section

open Englib.Run Englib.LinearRange

namespace Englib.Cert

/-- A point without one row of a conflict. -/
structure ConflictWitnessLit where
  /-- The row left out. -/
  row : Nat
  /-- The values of the unknowns, as `[unknown, value]`; the others are zero. -/
  point : Array (Nat × RatLit)
  deriving FromJson, ToJson, Repr

/-- One conflict. -/
structure ConflictLit where
  /-- The multipliers, as `[row, multiplier]`. -/
  «using» : Array (Nat × RatLit)
  /-- For each row used, a point that meets the others. -/
  without : Array ConflictWitnessLit
  deriving FromJson, ToJson, Repr

/-- Rows to drop, and a point that meets all the others. -/
structure ConflictRepairLit where
  /-- The names of the rows dropped. -/
  dropped : Array String
  /-- The values of the unknowns; the others are zero. -/
  point : Array (Nat × RatLit)
  deriving FromJson, ToJson, Repr

/-- Raw (untrusted) certificate. -/
structure MinimalConflictLit where
  /-- Must be `"minimal-conflict"`. -/
  kind : String
  /-- The names of the unknowns. -/
  unknowns : Array String
  /-- The limits. -/
  rows : Array LinearRowLit
  /-- The names of the rows that are assumptions and not measures. -/
  assumptions : Option (Array String) := none
  /-- The conflicts. -/
  conflicts : Array ConflictLit
  /-- How to restore agreement. -/
  repair : Option ConflictRepairLit := none
  deriving FromJson, ToJson, Repr

/-- A conflict with its witnesses. -/
structure Conflict where
  /-- The multipliers. -/
  «using» : List (Nat × Rat)
  /-- For each row used, its number and a point that meets the others. -/
  witnesses : List (Nat × Std.HashMap Nat Rat)

/-- The point given by a sparse list of values. -/
def sparsePoint (p : Std.HashMap Nat Rat) : Nat → Rat := fun j => p.getD j 0

/-- Whether the multipliers add up to nothing with a positive least value. -/
def contradicts (rows : Array Row) (l : List (Nat × Rat)) : Bool :=
  match combine rows l with
  | some (ts, s) => cancels ts && decide (0 < s)
  | none => false

/-- Whether `x` meets the rows of `l` other than row `i`. -/
def meetsOthers (rows : Array Row) (l : List (Nat × Rat)) (i : Nat) (x : Nat → Rat) : Bool :=
  l.all fun p => p.1 == i ||
    match rows[p.1]? with
    | some r => r.admits (value x r.terms)
    | none => false

/-- Whether the conflict holds and none of its rows can be left out. -/
def Conflict.ok (rows : Array Row) (c : Conflict) : Bool :=
  contradicts rows c.using &&
    c.using.all fun p => c.witnesses.any fun w =>
      w.1 == p.1 && meetsOthers rows c.using p.1 (sparsePoint w.2)

/-- Whether `x` meets every row that is not dropped. -/
def meetsKept (rows : Array Row) (dropped : Std.HashSet Nat) (x : Nat → Rat) : Bool :=
  (List.range rows.size).all fun i => dropped.contains i ||
    match rows[i]? with
    | some r => r.admits (value x r.terms)
    | none => true

/-- A verified `minimal-conflict` certificate. -/
structure VerifiedMinimalConflict where
  /-- The limits. -/
  rows : Array Row
  /-- Their names. -/
  names : Array String
  /-- The rows that are assumptions. -/
  assumptions : Std.HashSet Nat
  /-- The conflicts. -/
  conflicts : List Conflict
  /-- The rows dropped and the point that meets the others. -/
  repair : Option (Std.HashSet Nat × Std.HashMap Nat Rat)
  /-- **Proof**: each conflict holds and is minimal. -/
  valid : ∀ c ∈ conflicts, c.ok rows = true
  /-- **Proof**: the point of the repair meets every row kept. -/
  repaired : ∀ d p, repair = some (d, p) → meetsKept rows d (sparsePoint p) = true

/-- A sparse point of a certificate. -/
def conflictPoint (what : String) (n : Nat) (a : Array (Nat × RatLit)) :
    Except String (Std.HashMap Nat Rat) := do
  let l ← linearTerms what n a
  pure (l.foldl (fun p t => p.insert t.1 t.2) {})

/-- The name of a row, marked when it is an assumption. -/
def conflictName (names : Array String) (assumptions : Std.HashSet Nat) (i : Nat) : String :=
  s!"\"{names.getD i "?"}\"{if assumptions.contains i then " (assumption)" else ""}"

/-- Validate a raw `minimal-conflict` certificate. -/
def verifyMinimalConflict (c : MinimalConflictLit) : Except String VerifiedMinimalConflict := do
  unless c.kind = "minimal-conflict" do
    throw s!"kind: expected \"minimal-conflict\", got \"{c.kind}\""
  let n := c.unknowns.size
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
  let find (what name : String) : Except String Nat :=
    match index[name]? with
    | some i => pure i
    | none => throw s!"{what}: there is no row named \"{name}\""
  let assumptions ← (c.assumptions.getD #[]).foldlM (init := ({} : Std.HashSet Nat)) fun s a => do
    pure (s.insert (← find "assumptions" a))
  let conflicts ← c.conflicts.toList.mapM fun k => do
    let l ← linearTerms "conflicts" rows.size k.using "row"
    if l.isEmpty then throw "conflicts: a conflict uses no row"
    let mut seen : Std.HashSet Nat := {}
    for p in l do
      if p.2 = 0 then throw s!"conflicts: row {p.1} has the multiplier 0"
      if seen.contains p.1 then throw s!"conflicts: row {p.1} is used twice"
      seen := seen.insert p.1
    let witnesses ← k.without.toList.mapM fun w => do
      pure (w.row, ← conflictPoint "without" n w.point)
    pure ({ «using» := l, witnesses } : Conflict)
  if conflicts.isEmpty then throw "conflicts: none given"
  let repair ← c.repair.mapM fun r => do
    let dropped ← r.dropped.foldlM (init := ({} : Std.HashSet Nat)) fun s a => do
      pure (s.insert (← find "repair" a))
    pure (dropped, ← conflictPoint "repair" n r.point)
  let label (i : Nat) := conflictName names assumptions i
  if h : conflicts.all (·.ok rows) = true then
    if hr : (match repair with
        | some (d, p) => meetsKept rows d (sparsePoint p)
        | none => true) = true then
      pure { rows, names, assumptions, conflicts, repair, valid := List.all_eq_true.mp h,
             repaired := fun d p e => by rw [e] at hr; exact hr }
    else
      let (d, p) := repair.getD ({}, {})
      let bad := (List.range rows.size).filter fun i => !d.contains i &&
        match rows[i]? with
        | some r => !r.admits (value (sparsePoint p) r.terms)
        | none => false
      throw s!"repair: the point does not meet {", ".intercalate ((bad.take 5).map label)}: \
        another row has to be dropped, or the point changed"
  else
    match conflicts.find? fun k => !k.ok rows with
    | some k =>
      let who := ", ".intercalate ((k.using.take 8).map fun p => label p.1)
      if !contradicts rows k.using then
        throw s!"conflicts: the multipliers do not show that {who} cannot all hold"
      else
        let free := k.using.filter fun p => !(k.witnesses.any fun w =>
          w.1 == p.1 && meetsOthers rows k.using p.1 (sparsePoint w.2))
        throw s!"conflicts: the conflict of {who} is not shown to be minimal: no point meets the \
          others without {", ".intercalate ((free.take 3).map fun p => label p.1)}"
    | none => throw "conflicts: not proved"

/-- `verifyMinimalConflict` of a certificate's JSON value. -/
def verifyMinimalConflictOfJson (j : Json) : Except String VerifiedMinimalConflict := do
  verifyMinimalConflict (← fromJson? (α := MinimalConflictLit) j)

/-- Parse a JSON string and `verifyMinimalConflict` it. -/
def verifyMinimalConflictJson (s : String) : Except String VerifiedMinimalConflict := do
  let j ← Json.parse s
  verifyMinimalConflictOfJson j

/-- The conflicts and the repair in words. -/
def VerifiedMinimalConflict.describe (V : VerifiedMinimalConflict) : String :=
  let name (i : Nat) := conflictName V.names V.assumptions i
  let shown := (V.conflicts.take 3).map fun c =>
    s!"{", ".intercalate ((c.using.take 8).map fun p => name p.1)}\
      {if 8 < c.using.length then ", …" else ""} cannot all hold"
  let more := if 3 < V.conflicts.length then s!"; and {V.conflicts.length - 3} more conflicts"
    else ""
  let fix := match V.repair with
    | some (d, _) =>
      s!"; every other limit can be met without {", ".intercalate (d.toList.take 6 |>.map name)}"
    | none => ""
  s!"{"; ".intercalate shown}{more}; in each, leaving out any one removes that conflict{fix}"

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CoreOptimizationConflict

open Englib.Run Englib.Cert

/-- Checks `minimal-conflict` certificates. -/
def checkMinimalConflict : KindCheck := .json fun j => do
  let V ← verifyMinimalConflictOfJson j
  pure ("limits-in-conflict",
    s!"  ({V.describe}; ",
    ["the limits and the names are those of the object: the conflict says one of them is wrong, \
       not which"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "minimal-conflict", check := checkMinimalConflict }]

end Englib.Cert.Kinds.CoreOptimizationConflict
