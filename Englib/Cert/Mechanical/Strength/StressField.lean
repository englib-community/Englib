/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Mechanical.Strength.StressField.Defs

/-!
# Certificates: the stresses of a finite element result against a strength criterion (JSON)

A `stress-field` certificate gives the stresses at many points for one or more load cases, the
range of each load case's factor, and a strength criterion with its limits:

```json
{ "kind": "stress-field", "criterion": "von-mises", "limit": 235,
  "components": ["xx", "yy", "zz", "xy", "yz", "xz"],
  "cases": [
    {"name": "dead", "stress": {"file": "dead.npy", "sha256": "..."}, "factor": [1, "27/20"]},
    {"name": "wind", "stress": {"file": "wind.npy", "sha256": "..."}, "factor": ["-3/2", "3/2"]}] }
```

Each `stress` is a table with one row per point and one column per name of `components`. The
checker proves that every combination of factors in their ranges meets the criterion at every
point, and finds the peak: the point and the factors that come closest to the limit.

## Main definitions

* `Cert.NumberTable`: a table of exact numbers, read from the file's bytes when it is used.
* `Cert.StressFieldLit`, `Cert.VerifiedStressField`, `Cert.verifyStressFieldJson`.

## Main statements

* `Cert.VerifiedStressField.holds`, `Cert.VerifiedStressField.holds_peak`,
  `Cert.VerifiedStressField.peak_reached` (in
  `Englib.Cert.Mechanical.Strength.StressField.Meaning`).

## Tags

certificate, JSON, finite element, stress, von Mises, Tresca, Drucker-Prager, principal stress
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

open Englib.StressField

/-- A table of exact numbers. An array from a file stays in its binary form: an entry is read
from the bytes each time it is asked for, so a table of any size takes the memory of its file. -/
structure NumberTable where
  /-- The number of rows. -/
  rows : Nat
  /-- The number of columns. -/
  cols : Nat
  /-- The entry of a row and a column: numerator and denominator. -/
  get : Nat → Nat → Int × Nat

/-- A table from JSON: an array of rows of the same length, or an array from a file with two
axes. -/
def NumberTable.fromJson? (j : Json) : Except String NumberTable := do
  match j with
  | .blob b =>
    let ([r, c], [s, t]) := (b.shape, b.strides)
      | throw s!"a table with rows and columns expected, got an array of shape {b.shape}"
    let base := b.base
    let get := b.get
    pure ⟨r, c, fun i k => get (base + i * s + k * t)⟩
  | _ =>
    let a ← Englib.Run.fromJson? (α := Array (Array RatLit)) j
    let c := (a.getD 0 #[]).size
    for row in a, i in [0:a.size] do
      unless row.size = c do throw s!"row {i}: {row.size} numbers, the first row has {c}"
    pure ⟨a.size, c, fun i k => let e := (a.getD i #[]).getD k default; (e.num, e.den)⟩

instance : FromJson NumberTable := ⟨NumberTable.fromJson?⟩

/-- Raw (untrusted) load case. -/
structure StressCaseLit where
  /-- Name of the load case. -/
  name : String
  /-- The stresses: one row per point, one column per component. -/
  stress : NumberTable
  /-- Least and greatest factor (1 and 1 if left out). -/
  factor : Option (Array RatLit) := none
  deriving FromJson

/-- Raw (untrusted) `stress-field` certificate. -/
structure StressFieldLit where
  /-- Must be `"stress-field"`. -/
  kind : String
  /-- `"von-mises"`, `"tresca"`, `"principal"` or `"drucker-prager"`. -/
  criterion : String
  /-- The limit of the von Mises or Tresca stress, or `k` of Drucker–Prager. -/
  limit : Option RatLit := none
  /-- The limit of the greatest principal stress. -/
  tension : Option RatLit := none
  /-- The limit of the least principal stress (a positive number: a limit of compression). -/
  compression : Option RatLit := none
  /-- `α` of Drucker–Prager. -/
  alpha : Option RatLit := none
  /-- The component in each column. -/
  components : Array String
  /-- The load cases. -/
  cases : Array StressCaseLit
  /-- The number of each point in the finite element model, for the messages. -/
  ids : Option (Array Nat) := none
  /-- The unit of the stresses, for the messages. -/
  unit : Option String := none
  /-- Name of the part (for the report). -/
  name : Option String := none
  deriving FromJson

/-- A verified `stress-field` certificate. -/
structure VerifiedStressField where
  /-- The criterion and the load cases. -/
  field : Field
  /-- The data have a meaning: limits above 0, at least one point and one load case, ranges that
  are not empty. -/
  valid : field.Valid
  /-- The peak, in steps of the limits, and its point. -/
  peak : Nat × Nat
  /-- **Proof** that the peak is the one found over all points. -/
  isPeak : field.peak = some peak
  /-- **Proof** that it is within the limits. -/
  within : peak.1 ≤ steps
  /-- **Proof** that the point of the peak needs it. -/
  reached : peak.1 = 0 ∨ field.test peak.2 (peak.1 - 1) = false
  /-- The names of the load cases. -/
  names : List String
  /-- The number of each point, if given. -/
  ids : Option (Array Nat)
  /-- The unit of the stresses, for the messages. -/
  unit : Option String

/-- The column of each component, from the names of the columns: all six, or `xx`, `yy`, `zz`, `xy`
(plane strain, axial symmetry), or `xx`, `yy`, `xy` (plane stress: the others are 0). -/
def columnsOf (names : Array String) : Except String (Stress (Option Nat)) := do
  let l := names.toList
  let all := ["xx", "yy", "zz", "xy", "yz", "xz"]
  for n in l do
    unless all.contains n do throw s!"components: \"{n}\" is not one of {all}"
  unless l.eraseDups.length = l.length do throw "components: a component is given twice"
  unless l.length = 6 ∨ (l.length = 4 ∧ !l.contains "yz" ∧ !l.contains "xz") ∨
      (l.length = 3 ∧ l.contains "xx" ∧ l.contains "yy" ∧ l.contains "xy") do
    throw s!"components: all six ({", ".intercalate all}), or xx, yy, zz, xy (plane strain, axial \
      symmetry), or xx, yy, xy (plane stress), in the order of the columns; a missing component \
      would be taken as 0"
  let col := fun n => l.findIdx? (· == n)
  pure ⟨col "xx", col "yy", col "zz", col "xy", col "yz", col "xz"⟩

/-- The stress of a table at a row; a component without a column is 0. -/
def stressAt (T : NumberTable) (cols : Stress (Option Nat)) (p : Nat) : Stress Entry :=
  cols.map fun
    | some k => T.get p k
    | none => (0, 1)

/-- The criterion of the certificate, or why it cannot be read. -/
def critOf (c : StressFieldLit) : Except String (Crit Rat) := do
  let num (name : String) (o : Option RatLit) : Except String Rat := do
    let some r := o | throw s!"{name}: required for the criterion \"{c.criterion}\""
    if r.den == 0 then throw s!"{name}: zero denominator"
    pure r.toRat
  let positive (name : String) (o : Option RatLit) : Except String Rat := do
    let q ← num name o
    unless 0 < q do throw s!"{name}: a number above 0 expected, got {showShort q}"
    pure q
  let unused (l : List (String × Bool)) : Except String Unit := do
    for (n, given) in l do
      if given then throw s!"{n}: not a field of the criterion \"{c.criterion}\""
  match c.criterion with
  | "von-mises" | "tresca" =>
    unused [("tension", c.tension.isSome), ("compression", c.compression.isSome),
      ("alpha", c.alpha.isSome)]
    let l ← positive "limit" c.limit
    pure (if c.criterion == "tresca" then .tresca l else .mises l)
  | "principal" =>
    unused [("limit", c.limit.isSome), ("alpha", c.alpha.isSome)]
    if c.tension.isNone && c.compression.isNone then
      throw "tension, compression: at least one limit of the principal stresses is needed"
    let t ← if c.tension.isSome then some <$> positive "tension" c.tension else pure none
    let k ← if c.compression.isSome then some <$> positive "compression" c.compression
      else pure none
    pure (.principal t k)
  | "drucker-prager" =>
    unused [("tension", c.tension.isSome), ("compression", c.compression.isSome)]
    let a ← num "alpha" c.alpha
    unless 0 ≤ a do throw "alpha: a number not below 0 expected (tension is positive)"
    pure (.druckerPrager a 1 (← positive "limit" c.limit))
  | t => throw s!"criterion: \"von-mises\", \"tresca\", \"principal\" or \"drucker-prager\", got \
      \"{t}\""

/-- For the message: the factor of each load case (`true`: its greatest) of a combination that
fails the test at `a`. -/
def worstEnds (c : Crit Int) (a : Int) : Stress Int → List (Dir Int) → List Bool
  | _, [] => []
  | s, (d, lo, hi) :: t =>
    let s' := s.addMul lo d
    if boxOk c a s' t then true :: worstEnds c a (s.addMul hi d) t
    else false :: worstEnds c a s' t

/-- A number to six significant digits, for messages (the share of the limit beside it is the proved
bound). -/
def near (q : Rat) : String :=
  if q = 0 then "0" else
  let s := (10 : Rat) ^ (adviceExp q.abs + 3)
  showShort (((q * s + 1 / 2).floor : Rat) / s)

/-- What a criterion compares with its limit, and the value at the share `u` of the limits. -/
def critText (c : Crit Rat) (u : Rat) (unit : String) : String :=
  match c with
  | .mises l => s!"von Mises stress {near (u * l)}{unit} (limit {showShort l}{unit})"
  | .tresca l => s!"Tresca stress {near (u * l)}{unit} (limit {showShort l}{unit})"
  | .principal t k =>
    let a := t.map fun x => s!"greatest principal stress {near (u * x)}{unit} (limit \
      {showShort x}{unit})"
    let b := k.map fun x => s!"least principal stress {near (-(u * x))}{unit} (limit \
      {showShort (-x)}{unit})"
    " or ".intercalate (a.toList ++ b.toList)
  | .druckerPrager a _ l => s!"Drucker–Prager stress {showShort a} I₁ + √J₂ = \
      {near (u * l)}{unit} (limit {showShort l}{unit})"

/-- The criterion that decides at the point `w` of the peak: of two limits of the principal
stresses, the one that needs `k` steps there. For the message. -/
def governing (S : Field) (k w : Nat) : Crit Rat :=
  match S.crit with
  | .principal (some t) (some c) =>
    let only : Crit Rat := .principal (some t) none
    if { S with crit := only }.test w (k - 1) then .principal none (some c) else only
  | c => c

/-- The point of the peak in words: its row, its number in the model if given, and the factors. -/
def worstPointText (S : Field) (names : List String) (ids : Option (Array Nat)) (k w : Nat) :
    String :=
  let F := factorDen S.cases
  let x := dirs (S.cases.map (Case.toZ F S.crit.den)) w
  let ends := worstEnds S.crit.toZ (((k - 1) * F * x.1 : Nat) : Int) Stress.zero x.2
  let shown := (names.zip (S.cases.zip ends)).map fun (n, c, b) =>
    s!"{n} {showShort (if b then c.hi else c.lo)}"
  let id := match ids with
    | some a => s!" (id {a.getD w 0})"
    | none => ""
  s!"point {w}{id}" ++ if k = 0 then "" else s!" with the factors {", ".intercalate shown}"

/-- Validate a raw `stress-field` certificate. -/
def verifyStressField (c : StressFieldLit) : Except String VerifiedStressField := do
  unless c.kind = "stress-field" do
    throw s!"kind: expected \"stress-field\", got \"{c.kind}\""
  let crit ← critOf c
  let cols ← columnsOf c.components
  let some first := c.cases[0]? | throw "cases: at least one load case"
  let n := first.stress.rows
  unless 0 < n do throw "cases[0].stress: at least one point"
  let names := c.cases.toList.map (·.name)
  unless names.eraseDups.length = names.length do throw "cases: a name is given twice"
  let mut cases : List Case := []
  for x in c.cases, i in [0:c.cases.size] do
    unless x.stress.rows = n do
      throw s!"cases[{i}].stress: {x.stress.rows} points, the first load case has {n}"
    unless x.stress.cols = c.components.size do
      throw s!"cases[{i}].stress: {x.stress.cols} columns, {c.components.size} components"
    let (lo, hi) ← match x.factor with
      | none => pure ((1 : Rat), (1 : Rat))
      | some r => do
        checkVector s!"cases[{i}].factor" r 2
        pure (vecEntry r 0, vecEntry r 1)
    unless lo ≤ hi do
      throw s!"cases[{i}].factor: the least factor {showShort lo} is above the greatest \
        {showShort hi}"
    cases := ⟨stressAt x.stress cols, lo, hi⟩ :: cases
  if let some a := c.ids then
    unless a.size = n do throw s!"ids: {a.size} numbers for {n} points"
  let S : Field := ⟨crit, n, cases.reverse⟩
  let unit := (c.unit.map (" " ++ ·)).getD ""
  if hv : S.Valid then
    match hp : S.peak with
    | none => throw "cases: a zero denominator in a stress, or a stress beyond any limit"
    | some r =>
      if hw : r.1 ≤ steps then
        if hr : r.1 = 0 ∨ S.test r.2 (r.1 - 1) = false then
          pure ⟨S, hv, r, hp, hw, hr, names, c.ids, c.unit⟩
        else throw "internal: the peak is not needed"
      else
        let u : Rat := mkRat r.1 steps
        let F := factorDen S.cases
        let Z := S.cases.map (Case.toZ F S.crit.den)
        let cz := S.crit.toZ
        let over := Par.sum (fun p => if dirsOk cz F (dirs Z p) steps then 0 else 1)
          (List.range n)
        throw s!"{critText (governing S r.1 r.2) u unit}: {showShort u} times the limit\
          {if n = 1 then "" else s!" at the worst of {over} points above it (of {n})"}: \
          {worstPointText S names c.ids r.1 r.2}. \
          Fix: a limit at least {showShort (roundSig u true)} times as high, or every load case \
          multiplied by at most {showShort (roundSig (1 / u) false)}"
  else throw "criterion, cases: a limit that is not above 0, or an empty range"

/-- `verifyStressField` of a certificate's JSON value. -/
def verifyStressFieldOfJson (j : Json) : Except String VerifiedStressField := do
  let cert ← fromJson? (α := StressFieldLit) j
  verifyStressField cert

/-- Parse a JSON string and `verifyStressField` it. -/
def verifyStressFieldJson (s : String) : Except String VerifiedStressField := do
  let j ← Json.parse s
  verifyStressFieldOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.MechanicalStrengthStressField

open Englib.Run Englib.Cert Englib.StressField

/-- Checks `stress-field` certificates. -/
def checkStressField : KindCheck := .json fun j => do
  let V ← verifyStressFieldOfJson j
  let S := V.field
  let u : Rat := mkRat V.peak.1 steps
  let unit := (V.unit.map (" " ++ ·)).getD ""
  let zero : Entry → Bool := fun e => e.1 == 0
  let bad := if V.peak.1 == 0 && S.cases.all fun c => (List.range S.points).all fun p =>
      let s := c.at_ p
      zero s.xx && zero s.yy && zero s.zz && zero s.xy && zero s.yz && zero s.xz
    then some "every stress is 0: the file may hold no result" else none
  let count (n : Nat) (one : String) := s!"{n} {one}{if n = 1 then "" else "s"}"
  pure ({ name := "within-limits", bad := bad },
    s!"  ({count S.points "point"}, {count S.cases.length "load case"}, every factor in its range; \
      at most {showShort u} of the limit: {critText (governing S V.peak.1 V.peak.2) u unit}, at \
      {worstPointText S V.names V.ids V.peak.1 V.peak.2}; ",
    ["the stresses are right: loads, supports, mesh, and what the program does at nodes and at \
      sharp corners, where a finer mesh gives ever higher values",
      "the stresses are proportional to the loads (a linear model), if a factor has a range",
      "the criterion and its limits suit the material, the temperature and every point"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "stress-field", check := checkStressField }]

end Englib.Cert.Kinds.MechanicalStrengthStressField
