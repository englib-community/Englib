/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.UnitCheck
public import Englib.Core.Dimensional.Defs
public import Std.Data.HashMap

/-!
# Dimensional analysis (JSON)

Three certificate kinds (`Englib.Core.Dimensional`), the quantities given with their units as in
`unit-consistency` (SI symbols, `bases` and `units` declared by the certificate):

* `pi-groups`: the `groups` (each a product of powers of the quantities, `{"exponents":
  {quantity: exponent}}`) are dimensionless, independent and **complete** (Buckingham): every
  dimensionless product of the quantities is a product of powers of them, and any relation
  between the quantities that does not depend on the units is a relation between the groups.
  Optional `values` of the quantities and `bounds` on the groups (`{"group", "lower", "upper"}`):
  the values of dimensionless numbers (Reynolds, Froude …) within a range, exactly.
* `similitude`: a scale model. The quantities' values on the `model` and on the `prototype`
  (all but the `target`, the quantity measured on the model); every group not holding the target
  has the same value on both (exactly), except those listed in `unmatched`; the checker computes
  (or checks) the `prediction` of the target on the prototype, from the group that holds it.
* `normalized-equation`: an equation `∑ coefficient · ∏ quantity ^ power = 0` and its
  normalized form, each quantity written as a scale (a product of powers of `references`) times
  a dimensionless value, and divided by a `reference` scale; each normalized coefficient is a
  number times a dimensionless group of the references.

```json
{ "kind": "pi-groups",
  "quantities": [{"name": "F", "unit": "N"}, {"name": "rho", "unit": "kg/m3"},
                 {"name": "v", "unit": "m/s"}, {"name": "D", "unit": "m"},
                 {"name": "mu", "unit": "Pa s"}],
  "groups": [{"name": "drag coefficient", "exponents": {"F": 1, "rho": -1, "v": -2, "D": -2}},
             {"name": "Reynolds number", "exponents": {"rho": 1, "v": 1, "D": 1, "mu": -1}}] }
```

The checker finds the repeating quantities (dimensionally independent; or takes `repeating`),
and the inverses that prove the set complete, by exact elimination; only the identities they
satisfy are trusted (`Dimensional.PiSet.okB`). Values are converted to coherent SI units
exactly; a unit whose size involves `π` is refused for a value.

## Main definitions

* `Cert.verifyPiGroupsJson`, `Cert.verifySimilitudeJson`, `Cert.verifyNormalizedEquationJson`.

## Main statements

In `Englib.Cert.Core.Dimensional.Meaning`: `Cert.VerifiedPiGroups.pi_theorem`,
`Cert.VerifiedPiGroups.bounds_hold`, `Cert.VerifiedSimilitude.prediction`,
`Cert.VerifiedNormalizedEquation.normalized_iff`.

## Tags

certificate, JSON, dimensional analysis, Buckingham Π theorem, similitude, scale model,
dimensionless numbers, normalization, nondimensionalization
-/

@[expose] public section

open Englib.Run Englib.UnitCheck Englib.Dimensional

namespace Englib.Cert

/-! ### Shared pieces -/

/-- A dimensionless group (raw): a name and the exponent of each quantity in it (an object
`{quantity: exponent}`; a quantity left out has exponent 0). -/
structure DaGroupLit where
  /-- Name (Reynolds number, drag coefficient …). -/
  name : String
  /-- The exponents, by quantity name. -/
  exponents : Json
  deriving FromJson, ToJson

/-- A rational as a floating-point number, for messages only. -/
def daFloat (q : Rat) : Float := Float.ofInt q.num / Float.ofNat q.den

/-- A positive float in scientific notation with four significant digits, for messages only. -/
def daSci (x : Float) : String :=
  if x ≤ 0 then "0" else
    let e := (Float.log10 x).floor
    let m := x / Float.pow 10 e
    let t := toString ((m * 1000).round / 1000)
    let t := if t.contains '.' then
        String.ofList (t.toList.reverse.dropWhile (· == '0')).reverse else t
    let t := if t.endsWith "." then String.ofList t.toList.dropLast else t
    if e == 0 then t else s!"{t}e{e.toInt64}"

/-- The units a certificate may use (the catalogue, its `bases` and its `units`), and the names
of the base dimensions. -/
def daUnits (bases : Array String) (units : Array UcUnitLit) :
    Except String (Array String × (String → Except String UcUnit)) := do
  let names := baseSymbols ++ bases
  let mut declared : Std.HashMap String UcUnit := {}
  for b in bases, j in [0:bases.size] do
    if (lookup b).isSome || declared.contains b then
      throw s!"bases[{j}]: \"{b}\" is already a unit"
    declared := declared.insert b (.one, (Array.replicate (7 + j) 0).push 1)
  for u in units, j in [0:units.size] do
    let w := s!"units[{j}]"
    if (lookup u.symbol).isSome || declared.contains u.symbol then
      throw s!"{w}: \"{u.symbol}\" is already a unit"
    let d := declared
    let look (s : String) : Except String UcUnit := match d[s]?, lookup s with
      | some x, _ => pure x
      | none, some x => pure x
      | none, none => throw s!"\"{s}\" is not a unit"
    let base ← (ucParse look u.unit).mapError fun e => s!"{w}.unit: {e}"
    checkVector s!"{w}.value" #[u.value] 1
    let v := u.value.toRat
    unless 0 < v do throw s!"{w}.value: a unit's size must be positive"
    declared := declared.insert u.symbol (ucMul (⟨v, u.pi.getD 0⟩, #[]) base)
  let d := declared
  pure (names, fun s => match d[s]?, lookup s with
    | some x, _ => pure x
    | none, some x => pure x
    | none, none => throw s!"\"{s}\" is not a unit")

/-- The numbers of an object `{name: number}`, by index in `idx`. -/
def daObject (w what : String) (j : Json) (idx : Std.HashMap String Nat) :
    Except String (Array (Nat × Rat)) := do
  let some kv := j.getObj?.toOption | throw s!"{w}: expected an object of numbers by {what} name"
  let mut out : Array (Nat × Rat) := #[]
  for (nm, v) in kv.toList do
    let some i := idx.get? nm | throw s!"{w}: no {what} \"{nm}\""
    let r ← (fromJson? (α := RatLit) v).mapError fun e => s!"{w}.{nm}: {e}"
    checkVector s!"{w}.{nm}" #[r] 1
    out := out.push (i, r.toRat)
  pure out

/-- The inverse of a square matrix (its rows), by Gauss–Jordan elimination over the rationals;
`none` if it is singular. Its result is checked, not trusted. -/
def daInverse (A : Array (Array Rat)) : Option (Array (Array Rat)) := Id.run do
  let n := A.size
  let mut M : Array (Array Rat) := (Array.range n).map fun i =>
    (A.getD i #[]) ++ (Array.range n).map fun j => if i = j then (1 : Rat) else 0
  for c in [0:n] do
    let mut p : Option Nat := none
    for r in [c:n] do
      if p.isNone && (M.getD r #[]).getD c 0 != 0 then p := some r
    match p with
    | none => return none
    | some r =>
      let rowR := M.getD r #[]
      M := (M.set! r (M.getD c #[])).set! c rowR
      let pv := rowR.getD c 1
      let rowC := rowR.map (· / pv)
      M := M.set! c rowC
      for r2 in [0:n] do
        if r2 != c then
          let row2 := M.getD r2 #[]
          let f := row2.getD c 0
          if f != 0 then
            M := M.set! r2 ((Array.range (2 * n)).map fun j => row2.getD j 0 - f * rowC.getD j 0)
  return some (M.map fun row => row.extract n (2 * n))

/-- The pivot columns of a matrix (its rows), in order: a maximal set of independent columns,
the first ones possible. -/
def daPivots (A : Array (Array Rat)) (cols : Nat) : Array Nat := Id.run do
  let mut M := A
  let mut row := 0
  let mut piv : Array Nat := #[]
  for c in [0:cols] do
    let mut p : Option Nat := none
    for r in [row:M.size] do
      if p.isNone && (M.getD r #[]).getD c 0 != 0 then p := some r
    if let some r := p then
      let rowR := M.getD r #[]
      M := (M.set! r (M.getD row #[])).set! row rowR
      let pv := rowR.getD c 1
      for r2 in [row + 1:M.size] do
        let row2 := M.getD r2 #[]
        let f := row2.getD c 0 / pv
        if f != 0 then
          M := M.set! r2 ((Array.range cols).map fun j => row2.getD j 0 - f * rowR.getD j 0)
      piv := piv.push c
      row := row + 1
  return piv

/-- A dimension as text in base units (`kg m-1 s-2`, `1`). -/
def daDimsText (names : Array String) (d : Array Rat) : String :=
  let parts := (List.range d.size).filterMap fun i =>
    let e := d.getD i 0
    if e == 0 then none
    else some (if e == 1 then names.getD i "?" else s!"{names.getD i "?"}{showShort e}")
  if parts.isEmpty then "1" else " ".intercalate parts

/-- A set of groups, checked complete (`PiSet.okB`), with the names and units of its
quantities. -/
structure DaSet where
  /-- The groups and the data of the proof. -/
  P : PiSet
  /-- **Proof** of the check. -/
  ok : P.okB = true
  /-- Names of the quantities. -/
  qNames : Array String
  /-- Names of the groups. -/
  gNames : Array String
  /-- The unit of each quantity: its size in coherent SI units and its dimension. -/
  qUnits : Array UcUnit
  /-- Names of the base dimensions. -/
  bNames : Array String

/-- The repeating quantities' names, for messages. -/
def DaSet.repText (S : DaSet) : String :=
  ", ".intercalate ((List.finRange S.P.r).map fun j => S.qNames.getD (S.P.rep j).val "?")

/-- Read and check the quantities and groups of a certificate: each group dimensionless, and the
set complete and independent. -/
def daSet (bases : Array String) (units : Array UcUnitLit) (quantities : Array UcQuantityLit)
    (groups : Array DaGroupLit) (repeating : Option (Array String)) : Except String DaSet := do
  let (bNames, look) ← daUnits bases units
  let n := quantities.size
  needSome "quantities" "quantity" n
  let m := bNames.size
  let mut qidx : Std.HashMap String Nat := {}
  let mut qUnits : Array UcUnit := #[]
  for q in quantities, j in [0:n] do
    if qidx.contains q.name then throw s!"quantities[{j}]: \"{q.name}\" is listed twice"
    qidx := qidx.insert q.name j
    qUnits := qUnits.push (← (ucParse look q.unit).mapError
      fun e => s!"quantities[{j}] ({q.name}).unit: {e}")
  let Dm : Array (Array Rat) := (Array.range m).map fun b =>
    (Array.range n).map fun q => (((qUnits.getD q default).2.getD b 0 : Int) : Rat)
  let k := groups.size
  let mut gidx : Std.HashMap String Nat := {}
  let mut Gm : Array (Array Rat) := #[]
  for g in groups, i in [0:k] do
    let w := s!"groups[{i}] ({g.name})"
    if gidx.contains g.name then throw s!"{w}: the name is used twice"
    gidx := gidx.insert g.name i
    let es ← daObject s!"{w}.exponents" "quantity" g.exponents qidx
    let mut row : Array Rat := Array.replicate n 0
    for (q, e) in es do row := row.set! q (row.getD q 0 + e)
    if row.all (· == 0) then throw s!"{w}: a group needs at least one exponent other than 0"
    let dim := (Array.range m).map fun b =>
      ((List.range n).map fun q => (Dm.getD b #[]).getD q 0 * row.getD q 0).sum
    unless dim.all (· == 0) do
      throw s!"{w}: not dimensionless: its dimension is {daDimsText bNames dim}"
    Gm := Gm.push row
  let rank := (daPivots Dm n).size
  let rep : Array Nat ← match repeating with
    | none => pure (daPivots Dm n)
    | some names => names.mapM fun nm => match qidx.get? nm with
      | some q => pure q
      | none => throw s!"repeating: no quantity \"{nm}\""
  let r := rep.size
  unless r == rank do
    throw s!"the {n} quantities have {rank} dimensionally independent ones (the rank of their \
      dimensions){if repeating.isSome then s!", but {r} are given as repeating" else ""}"
  unless r + k == n do
    throw s!"{n} quantities with {rank} dimensionally independent ones need {n - rank} groups \
      (Buckingham), {k} given"
  let nonrep : Array Nat := (Array.range n).filter fun q => !rep.contains q
  unless nonrep.size == k do throw "repeating: a quantity is listed twice"
  -- left inverse of the repeating quantities' dimensions: (DᵣᵀDᵣ)⁻¹ Dᵣᵀ
  let Dr : Array (Array Rat) := (Array.range m).map fun b =>
    rep.map fun q => (Dm.getD b #[]).getD q 0
  let gram : Array (Array Rat) := (Array.range r).map fun i => (Array.range r).map fun j =>
    ((List.range m).map fun b => (Dr.getD b #[]).getD i 0 * (Dr.getD b #[]).getD j 0).sum
  let some gi := daInverse gram
    | throw s!"repeating: the quantities given are not dimensionally independent"
  let Lm : Array (Array Rat) := (Array.range r).map fun i => (Array.range m).map fun b =>
    ((List.range r).map fun j => (gi.getD i #[]).getD j 0 * (Dr.getD b #[]).getD j 0).sum
  let Mm : Array (Array Rat) := (Array.range k).map fun i =>
    nonrep.map fun q => (Gm.getD i #[]).getD q 0
  let some Nm := daInverse Mm
    | throw s!"the groups are not independent: some product of powers of them is 1, or they \
        do not involve every quantity outside the repeating ones \
        ({", ".intercalate (rep.toList.map fun q => (quantities[q]?.map (·.name)).getD "?")})"
  if hrk : r + k = n then
    let fb : Fin n → Fin r ⊕ Fin k := fun q =>
      if h : q.val < r then .inl ⟨q.val, h⟩ else .inr ⟨q.val - r, by omega⟩
    let P : PiSet := {
      n := n, m := m, k := k, r := r
      D := fun b q => (Dm.getD b.val #[]).getD q.val 0
      G := fun i q => (Gm.getD i.val #[]).getD q.val 0
      rep := fun j => if h : rep.getD j.val 0 < n then ⟨_, h⟩ else ⟨0, by have := j.isLt; omega⟩
      nonrep := fun i => if h : nonrep.getD i.val 0 < n then ⟨_, h⟩
        else ⟨0, by have := i.isLt; omega⟩
      side := fun q => match rep.idxOf? q.val with
        | some j => if h : j < r then .inl ⟨j, h⟩ else fb q
        | none => match nonrep.idxOf? q.val with
          | some i => if h : i < k then .inr ⟨i, h⟩ else fb q
          | none => fb q
      L := fun i b => (Lm.getD i.val #[]).getD b.val 0
      N := fun i j => (Nm.getD i.val #[]).getD j.val 0 }
    if h : P.okB = true then
      return ⟨P, h, quantities.map (·.name), groups.map (·.name), qUnits, bNames⟩
    else throw "internal: the identities of the proof do not hold"
  else throw "internal: counts"

/-- The values of quantities (an object `{quantity: value}`, each in its quantity's unit) in
coherent SI units, `default` for those left out; refused if not positive, or if a unit's size
involves `π`. -/
def daValues (S : DaSet) (w : String) (j : Json) (dflt : Rat) :
    Except String (Array Rat × Array Bool) := do
  let mut qidx : Std.HashMap String Nat := {}
  for nm in S.qNames, q in [0:S.qNames.size] do qidx := qidx.insert nm q
  let vs ← daObject w "quantity" j qidx
  let mut x : Array Rat := Array.replicate S.qNames.size dflt
  let mut given : Array Bool := Array.replicate S.qNames.size false
  for (q, v) in vs do
    let nm := S.qNames.getD q "?"
    unless 0 < v do throw s!"{w}.{nm}: a value must be positive (a magnitude)"
    let sc := (S.qUnits.getD q default).1
    unless sc.e == 0 do
      throw s!"{w}.{nm}: the size of its unit involves π; give its quantity a unit without π"
    x := x.set! q (v * sc.q)
    given := given.set! q true
  pure (x, given)

/-- The least common multiple of the denominators of a group's exponents: its value to this
power is rational when the quantities are. -/
def daPower (P : PiSet) (i : Fin P.k) : Nat :=
  (List.finRange P.n).foldl (fun d q => Nat.lcm d (P.G i q).den) 1

/-- Whether `x` is positive everywhere. -/
def daPosB (P : PiSet) (x : Fin P.n → Rat) : Bool := (List.finRange P.n).all fun q => 0 < x q

/-! ### `pi-groups` -/

/-- A range for a group's value (raw), each limit optional and at least 0. -/
structure DaBoundLit where
  /-- Name of the group. -/
  group : String
  /-- Lower limit (default none). -/
  lower : Option RatLit := none
  /-- Upper limit (default none). -/
  upper : Option RatLit := none
  deriving FromJson, ToJson

/-- Raw (untrusted) `pi-groups` certificate. -/
structure PiGroupsLit where
  /-- Must be `"pi-groups"`. -/
  kind : String
  /-- Further base dimensions (optional). -/
  bases : Option (Array String) := none
  /-- Units declared by the certificate (optional). -/
  units : Option (Array UcUnitLit) := none
  /-- The quantities and their units. -/
  quantities : Array UcQuantityLit
  /-- The groups. -/
  groups : Array DaGroupLit
  /-- The repeating quantities (optional; found by the checker otherwise). -/
  repeating : Option (Array String) := none
  /-- Values of the quantities, each in its unit (optional). -/
  values : Option Json := none
  /-- Ranges of the groups' values (optional; needs `values`). -/
  bounds : Option (Array DaBoundLit) := none
  /-- A name (optional). -/
  name : Option String := none
  deriving FromJson, ToJson

/-- A range checked for group `i`: `(i, d, lower, upper)`, the group's value to the power `d`
compared exactly with the limits to the power `d`. -/
def boundOkB (P : PiSet) (x : Fin P.n → Rat) (b : Fin P.k × Nat × Option Rat × Option Rat) :
    Bool :=
  b.2.1 != 0 && P.intPowB b.1 b.2.1 &&
  (match b.2.2.1 with
    | some l => decide (0 ≤ l) && decide (l ^ b.2.1 ≤ P.powVal b.1 b.2.1 x)
    | none => true) &&
  (match b.2.2.2 with
    | some h => decide (0 ≤ h) && decide (P.powVal b.1 b.2.1 x ≤ h ^ b.2.1)
    | none => true)

/-- A verified `pi-groups` certificate. -/
structure VerifiedPiGroups where
  /-- The groups, checked complete. -/
  S : DaSet
  /-- The values of the quantities in coherent SI units (1 where none is given). -/
  x : Fin S.P.n → Rat
  /-- Whether values were given. -/
  hasValues : Bool
  /-- The ranges checked. -/
  bounds : List (Fin S.P.k × Nat × Option Rat × Option Rat)
  /-- **Proof**: the values are positive. -/
  xPos : daPosB S.P x = true
  /-- **Proof**: every range holds. -/
  boundsOk : bounds.all (boundOkB S.P x) = true

/-- Validate a raw `pi-groups` certificate. -/
def verifyPiGroups (c : PiGroupsLit) : Except String VerifiedPiGroups := do
  unless c.kind = "pi-groups" do throw s!"kind: expected \"pi-groups\", got \"{c.kind}\""
  let S ← daSet (c.bases.getD #[]) (c.units.getD #[]) c.quantities c.groups c.repeating
  let (xa, given) ← match c.values with
    | some j => daValues S "values" j 1
    | none => pure (Array.replicate S.qNames.size 1, Array.replicate S.qNames.size false)
  let x : Fin S.P.n → Rat := fun q => xa.getD q.val 1
  let bs := c.bounds.getD #[]
  if !bs.isEmpty && c.values.isNone then throw "bounds: give the `values` of the quantities"
  let mut bounds : Array (Fin S.P.k × Nat × Option Rat × Option Rat) := #[]
  for b in bs, j in [0:bs.size] do
    let w := s!"bounds[{j}] ({b.group})"
    let some gi := S.gNames.idxOf? b.group | throw s!"{w}: no group \"{b.group}\""
    if h : gi < S.P.k then
      let i : Fin S.P.k := ⟨gi, h⟩
      for q in List.finRange S.P.n do
        if S.P.G i q != 0 && !given.getD q.val false then
          throw s!"{w}: give the value of \"{S.qNames.getD q.val "?"}\""
      checkVector w (b.lower.toArray ++ b.upper.toArray)
        (b.lower.toArray.size + b.upper.toArray.size)
      let lo := b.lower.map RatLit.toRat
      let hi := b.upper.map RatLit.toRat
      if let some l := lo then unless 0 ≤ l do throw s!"{w}.lower: must be at least 0"
      if let some u := hi then unless 0 ≤ u do throw s!"{w}.upper: must be at least 0"
      let d := daPower S.P i
      let entry := (i, d, lo, hi)
      unless boundOkB S.P x entry do
        let v := (daFloat (S.P.powVal i d x)) ^ (1 / d.toFloat)
        throw s!"{w}: the value of {b.group} is about {daSci v}, outside \
          [{(lo.map showShort).getD "0"}, {(hi.map showShort).getD "∞"}]"
      bounds := bounds.push entry
    else throw s!"{w}: no group \"{b.group}\""
  if hp : daPosB S.P x = true then
    if hb : bounds.toList.all (boundOkB S.P x) = true then
      return ⟨S, x, c.values.isSome, bounds.toList, hp, hb⟩
    else throw "internal: bounds"
  else throw "values: must be positive"

/-- `verifyPiGroups` of a certificate's JSON value. -/
def verifyPiGroupsOfJson (j : Json) : Except String VerifiedPiGroups := do
  verifyPiGroups (← fromJson? (α := PiGroupsLit) j)

/-- Parse a JSON string and `verifyPiGroups` it. -/
def verifyPiGroupsJson (s : String) : Except String VerifiedPiGroups := do
  verifyPiGroupsOfJson (← Json.parse s)

/-! ### `similitude` -/

/-- Raw (untrusted) `similitude` certificate. -/
structure SimilitudeLit where
  /-- Must be `"similitude"`. -/
  kind : String
  /-- Further base dimensions (optional). -/
  bases : Option (Array String) := none
  /-- Units declared by the certificate (optional). -/
  units : Option (Array UcUnitLit) := none
  /-- The quantities and their units. -/
  quantities : Array UcQuantityLit
  /-- The groups (a complete set). -/
  groups : Array DaGroupLit
  /-- The repeating quantities (optional). -/
  repeating : Option (Array String) := none
  /-- The values on the model, each in its quantity's unit (all quantities). -/
  model : Json
  /-- The values on the prototype (all quantities but the target). -/
  prototype : Json
  /-- The quantity measured on the model and predicted for the prototype. -/
  target : String
  /-- The prediction for the prototype, in the target's unit (computed when the target's group
  has integer exponents and the target exponent ±1, else required). -/
  prediction : Option RatLit := none
  /-- Groups not matched between model and prototype, assumed not to matter (optional). -/
  unmatched : Option (Array String) := none
  /-- A name (optional). -/
  name : Option String := none
  deriving FromJson, ToJson

/-- The check of a scale model: positive values, the prototype's target at the prediction, the
target in group `t` (exponent not 0), the prediction giving the prototype the model's value of
group `t`, and every matched group free of the target and equal on both (each compared to the
power `ds i`). -/
def simOkB (P : PiSet) (xm xp : Fin P.n → Rat) (t : Fin P.k) (T : Fin P.n)
    (matched : List (Fin P.k)) (ds : Fin P.k → Nat) (pred : Rat) : Bool :=
  daPosB P xm && daPosB P xp && xp T == pred && P.G t T != 0 && ds t != 0 &&
    P.intPowB t (ds t) && P.powVal t (ds t) xp == P.powVal t (ds t) xm &&
    matched.all fun i => P.G i T == 0 && ds i != 0 && P.intPowB i (ds i) &&
      P.powVal i (ds i) xm == P.powVal i (ds i) xp

/-- A verified `similitude` certificate. -/
structure VerifiedSimilitude where
  /-- The groups, checked complete. -/
  S : DaSet
  /-- The model's values (coherent SI). -/
  xm : Fin S.P.n → Rat
  /-- The prototype's values, the target at the prediction (coherent SI). -/
  xp : Fin S.P.n → Rat
  /-- The group holding the target. -/
  t : Fin S.P.k
  /-- The target. -/
  T : Fin S.P.n
  /-- The matched groups. -/
  matched : List (Fin S.P.k)
  /-- The power each group is compared to. -/
  ds : Fin S.P.k → Nat
  /-- The prediction (coherent SI). -/
  pred : Rat
  /-- The prediction in the target's unit. -/
  predUnit : Rat
  /-- The unmatched groups. -/
  unmatched : Array String
  /-- **Proof** of the check. -/
  ok : simOkB S.P xm xp t T matched ds pred = true

/-- Validate a raw `similitude` certificate. -/
def verifySimilitude (c : SimilitudeLit) : Except String VerifiedSimilitude := do
  unless c.kind = "similitude" do throw s!"kind: expected \"similitude\", got \"{c.kind}\""
  let S ← daSet (c.bases.getD #[]) (c.units.getD #[]) c.quantities c.groups c.repeating
  let P := S.P
  let some Ti := S.qNames.idxOf? c.target | throw s!"target: no quantity \"{c.target}\""
  if hT : Ti < P.n then
    let T : Fin P.n := ⟨Ti, hT⟩
    let (xma, gm) ← daValues S "model" c.model 1
    for q in List.finRange P.n do
      unless gm.getD q.val false do
        throw s!"model: give the value of \"{S.qNames.getD q.val "?"}\""
    let (xpa, gp) ← daValues S "prototype" c.prototype 1
    if gp.getD Ti false then
      throw s!"prototype: the target \"{c.target}\" is what is predicted; leave it out"
    for q in List.finRange P.n do
      unless q == T || gp.getD q.val false do
        throw s!"prototype: give the value of \"{S.qNames.getD q.val "?"}\""
    let xm : Fin P.n → Rat := fun q => xma.getD q.val 1
    let holding := (List.finRange P.k).filter fun i => P.G i T != 0
    let t ← match holding with
      | [t] => pure t
      | [] => throw s!"target: no group holds \"{c.target}\""
      | _ => throw s!"target: \"{c.target}\" is in several groups; choose the groups so that \
          it is in one only (a complete set can always be chosen so)"
    let unm := c.unmatched.getD #[]
    for u in unm do
      unless S.gNames.contains u do throw s!"unmatched: no group \"{u}\""
      if S.gNames.idxOf? u == some t.val then
        throw s!"unmatched: \"{u}\" holds the target; it is the group that gives the prediction"
    let matched := (List.finRange P.k).filter fun i =>
      i != t && !unm.contains (S.gNames.getD i.val "")
    let ds : Fin P.k → Nat := fun i => daPower P i
    -- the target's factor in group t, to the power ds t
    let dt := ds t
    let e : Int := ((dt : Rat) * P.G t T).num
    let unitT := (S.qUnits.getD Ti default).1
    unless unitT.e == 0 do throw "target: the size of its unit involves π"
    let xp1 : Fin P.n → Rat := fun q => if q = T then 1 else xpa.getD q.val 1
    let rest := P.powVal t dt xp1
    let want := P.powVal t dt xm
    -- the prediction: pred ^ e · rest = want
    let predSI ← match c.prediction with
      | some p => do
        checkVector "prediction" #[p] 1
        unless 0 < p.toRat do throw "prediction: must be positive"
        pure (p.toRat * unitT.q)
      | none =>
        if e == 1 then pure (want / rest)
        else if e == -1 then pure (rest / want)
        else if dt != 1 then throw s!"prediction: the group that holds the target \
          ({S.gNames.getD t.val ""}) has fractional exponents; give the prediction (it is \
          checked exactly) or write the group with integer exponents and the target to the \
          power 1"
        else throw s!"prediction: the target has exponent {showShort (P.G t T)} in its group \
          ({S.gNames.getD t.val ""}); give the prediction (it is checked exactly) or write the \
          group with the target to the power 1"
    let xp : Fin P.n → Rat := fun q => if q = T then predSI else xpa.getD q.val 1
    for i in matched do
      unless P.powVal i (ds i) xm == P.powVal i (ds i) xp do
        let vm := (daFloat (P.powVal i (ds i) xm)) ^ (1 / (ds i).toFloat)
        let vp := (daFloat (P.powVal i (ds i) xp)) ^ (1 / (ds i).toFloat)
        throw s!"group \"{S.gNames.getD i.val ""}\" differs: about {daSci vm} on the model, \
          {daSci vp} on the prototype (list it in `unmatched` if it is assumed not to matter)"
    unless P.powVal t dt xp == want do
      throw s!"prediction: {showShort (predSI / unitT.q)} does not give the prototype the \
        model's value of \"{S.gNames.getD t.val ""}\""
    if h : simOkB P xm xp t T matched ds predSI = true then
      return ⟨S, xm, xp, t, T, matched, ds, predSI, predSI / unitT.q, unm, h⟩
    else throw "the scale model check failed (a value is not positive)"
  else throw s!"target: no quantity \"{c.target}\""

/-- `verifySimilitude` of a certificate's JSON value. -/
def verifySimilitudeOfJson (j : Json) : Except String VerifiedSimilitude := do
  verifySimilitude (← fromJson? (α := SimilitudeLit) j)

/-- Parse a JSON string and `verifySimilitude` it. -/
def verifySimilitudeJson (s : String) : Except String VerifiedSimilitude := do
  verifySimilitudeOfJson (← Json.parse s)

/-! ### `normalized-equation` -/

/-- A term of the equation (raw): a coefficient and the integer power of each quantity (an
object `{quantity: power}`). -/
structure NeTermLit where
  /-- The coefficient. -/
  coefficient : RatLit
  /-- The powers, by quantity name. -/
  factors : Json
  deriving FromJson, ToJson

/-- A number times a product of integer powers of the references (raw). -/
structure NeGroupLit where
  /-- The number. -/
  coefficient : RatLit
  /-- The powers, by reference name (default: none). -/
  group : Option Json := none
  deriving FromJson, ToJson

/-- Raw (untrusted) `normalized-equation` certificate. -/
structure NormalizedEquationLit where
  /-- Must be `"normalized-equation"`. -/
  kind : String
  /-- Further base dimensions (optional). -/
  bases : Option (Array String) := none
  /-- Units declared by the certificate (optional). -/
  units : Option (Array UcUnitLit) := none
  /-- The quantities of the equation and their units. -/
  quantities : Array UcQuantityLit
  /-- The reference quantities and their units. -/
  references : Array UcQuantityLit
  /-- The scale of each quantity: `{quantity: {reference: power}}`. -/
  scales : Json
  /-- The terms of the equation `∑ terms = 0`. -/
  terms : Array NeTermLit
  /-- The reference scale the equation is divided by. -/
  reference : NeGroupLit
  /-- The normalized coefficient of each term, in order. -/
  normalized : Array NeGroupLit
  /-- A name (optional). -/
  name : Option String := none
  deriving FromJson, ToJson

/-- A verified `normalized-equation` certificate. -/
structure VerifiedNormalizedEquation where
  /-- The equation and its normalization. -/
  E : NormEq
  /-- **Proof** of the check. -/
  ok : E.okB = true
  /-- Names of the references. -/
  refNames : Array String

/-- An integer from a rational exponent, or why not. -/
def neInt (w : String) (r : Rat) : Except String Int :=
  if r.den == 1 then pure r.num else throw s!"{w}: an integer power is expected"

/-- Validate a raw `normalized-equation` certificate. -/
def verifyNormalizedEquation (c : NormalizedEquationLit) :
    Except String VerifiedNormalizedEquation := do
  unless c.kind = "normalized-equation" do
    throw s!"kind: expected \"normalized-equation\", got \"{c.kind}\""
  let (bNames, look) ← daUnits (c.bases.getD #[]) (c.units.getD #[])
  let parse (w : String) (qs : Array UcQuantityLit) :
      Except String (Std.HashMap String Nat × Array UcUnit) := do
    let mut idx : Std.HashMap String Nat := {}
    let mut us : Array UcUnit := #[]
    for q in qs, j in [0:qs.size] do
      if idx.contains q.name then throw s!"{w}[{j}]: \"{q.name}\" is listed twice"
      idx := idx.insert q.name j
      us := us.push (← (ucParse look q.unit).mapError fun e => s!"{w}[{j}] ({q.name}).unit: {e}")
    pure (idx, us)
  let (qidx, qU) ← parse "quantities" c.quantities
  let (ridx, rU) ← parse "references" c.references
  let n := c.quantities.size
  let p := c.references.size
  let T := c.terms.size
  needSome "terms" "term" T
  -- the unit of a product of powers of the references
  let refUnit (es : Array Int) : UcUnit := (List.range p).foldl
    (fun acc j => ucMul acc (ucPow (rU.getD j default) (es.getD j 0))) (.one, #[])
  let sameUnit (a b : UcUnit) : Bool := a.1 == b.1 && Dims.eq a.2 b.2
  let ints (w : String) (j : Json) (idx : Std.HashMap String Nat) (len : Nat) (what : String) :
      Except String (Array Int) := do
    let es ← daObject w what j idx
    let mut out : Array Int := Array.replicate len 0
    for (i, e) in es do out := out.set! i (out.getD i 0 + (← neInt s!"{w}" e))
    pure out
  -- scales
  let some skv := c.scales.getObj?.toOption
    | throw "scales: expected an object {quantity: {reference: power}}"
  let mut scale : Array (Array Int) := Array.replicate n (Array.replicate p 0)
  let mut have_ : Array Bool := Array.replicate n false
  for (nm, j) in skv.toList do
    let some q := qidx.get? nm | throw s!"scales: no quantity \"{nm}\""
    let es ← ints s!"scales.{nm}" j ridx p "reference"
    unless sameUnit (refUnit es) (qU.getD q default) do
      throw s!"scales.{nm}: the scale is not in the unit of \"{nm}\" (same dimension and same \
        size of unit needed, so that the scaled value is a pure number)"
    scale := scale.set! q es
    have_ := have_.set! q true
  for q in [0:n] do
    unless have_.getD q false do
      throw s!"scales: give the scale of \"{(c.quantities[q]?.map (·.name)).getD "?"}\""
  -- terms
  let mut a : Array (Array Int) := #[]
  let mut cs : Array Rat := #[]
  for t in c.terms, i in [0:T] do
    checkVector s!"terms[{i}].coefficient" #[t.coefficient] 1
    cs := cs.push t.coefficient.toRat
    a := a.push (← ints s!"terms[{i}].factors" t.factors qidx n "quantity")
  -- the reference scale and the normalized coefficients
  checkVector "reference.coefficient" #[c.reference.coefficient] 1
  let sNum := c.reference.coefficient.toRat
  if sNum == 0 then throw "reference.coefficient: must not be 0"
  let sExp ← match c.reference.group with
    | some j => ints "reference.group" j ridx p "reference"
    | none => pure (Array.replicate p 0)
  unless c.normalized.size == T do
    throw s!"normalized: {T} coefficients expected (one per term), got {c.normalized.size}"
  let mut κs : Array Rat := #[]
  let mut gs : Array (Array Int) := #[]
  for g in c.normalized, i in [0:T] do
    let w := s!"normalized[{i}]"
    checkVector s!"{w}.coefficient" #[g.coefficient] 1
    let ge ← match g.group with
      | some j => ints s!"{w}.group" j ridx p "reference"
      | none => pure (Array.replicate p 0)
    let u := refUnit ge
    unless u.2.all (· == 0) && u.1 == Scale.one do
      throw s!"{w}: the group is not a pure number (its dimension is \
        {daDimsText bNames (u.2.map fun z => ((z : Int) : Rat))}, the size of its unit \
        {ucScaleText u.1})"
    -- the expected normalized coefficient
    let want : Array Int := (Array.range p).map fun j =>
      ((List.range n).map fun q => (a.getD i #[]).getD q 0 * (scale.getD q #[]).getD j 0).sum -
        sExp.getD j 0
    let κ := cs.getD i 0 / sNum
    unless ge == want do
      let wantText := " ".intercalate ((List.range p).filterMap fun j =>
        let e := want.getD j 0
        if e == 0 then none
        else some s!"{(c.references[j]?.map (·.name)).getD "?"}^{e}")
      throw s!"{w}: the group should be {if wantText.isEmpty then "1" else wantText} (the term's \
        scales over the reference scale)"
    unless g.coefficient.toRat == κ do
      throw s!"{w}.coefficient: should be {showShort κ} (the term's coefficient over the \
        reference scale's)"
    κs := κs.push g.coefficient.toRat
    gs := gs.push ge
  let E : NormEq := {
    T := T, n := n, p := p
    c := fun t => cs.getD t.val 0
    a := fun t q => (a.getD t.val #[]).getD q.val 0
    e := fun q j => ((scale.getD q.val #[]).getD j.val 0 : Rat)
    sNum := sNum
    sExp := fun j => (sExp.getD j.val 0 : Rat)
    κ := fun t => κs.getD t.val 0
    g := fun t j => ((gs.getD t.val #[]).getD j.val 0 : Rat) }
  if h : E.okB = true then return ⟨E, h, c.references.map (·.name)⟩
  else throw "internal: the normalization does not check"

/-- `verifyNormalizedEquation` of a certificate's JSON value. -/
def verifyNormalizedEquationOfJson (j : Json) : Except String VerifiedNormalizedEquation := do
  verifyNormalizedEquation (← fromJson? (α := NormalizedEquationLit) j)

/-- Parse a JSON string and `verifyNormalizedEquation` it. -/
def verifyNormalizedEquationJson (s : String) : Except String VerifiedNormalizedEquation := do
  verifyNormalizedEquationOfJson (← Json.parse s)

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CoreDimensional

open Englib.Run Englib.Cert Englib.Dimensional

/-- Checks `pi-groups` certificates. -/
def checkPiGroups : KindCheck := .json fun j => do
  let V ← verifyPiGroupsOfJson j
  let P := V.S.P
  let vals := if !V.hasValues then "" else
    "; values: " ++ ", ".intercalate ((List.finRange P.k).map fun i =>
      let d := daPower P i
      s!"{V.S.gNames.getD i.val "?"} ≈ {daSci ((daFloat (P.powVal i d V.x)) ^ (1 / d.toFloat))}")
  let bnd := if V.bounds.isEmpty then "" else s!"; {V.bounds.length} ranges hold"
  pure ("complete",
    s!"  ({P.k} dimensionless groups of {P.n} quantities, {P.r} of them dimensionally \
      independent ({V.S.repText}): the groups are independent and every dimensionless product \
      of the quantities is a product of powers of them, so any relation between the quantities \
      that does not depend on the units is a relation between the groups (Buckingham){vals}\
      {bnd}; ",
    ["the list of quantities: that the phenomenon depends on these and no others (the Π \
       theorem says nothing about a quantity left out)"])

/-- Checks `similitude` certificates. -/
def checkSimilitude : KindCheck := .json fun j => do
  let V ← verifySimilitudeOfJson j
  let tn := V.S.qNames.getD V.T.val "?"
  let unm := if V.unmatched.isEmpty then [] else
    [s!"that the unmatched groups ({", ".intercalate V.unmatched.toList}) do not change the \
      result (a partial similarity)"]
  pure ("predicted",
    s!"  ({if V.matched.length == 1 then "1 group" else s!"{V.matched.length} groups"} equal \
      on the model and the prototype; the prototype's \
      {tn} is {showShort V.predUnit} (about {daSci (daFloat V.predUnit)}) in its unit, from \
      \"{V.S.gNames.getD V.t.val "?"}\"; ",
    ["the list of quantities: that the phenomenon depends on these and no others",
      s!"that the physics relates the groups so that \"{V.S.gNames.getD V.t.val "?"}\" is a \
        function of the matched ones (the same law at both scales)"] ++ unm)

/-- Checks `normalized-equation` certificates. -/
def checkNormalizedEquation : KindCheck := .json fun j => do
  let V ← verifyNormalizedEquationOfJson j
  pure ("equivalent",
    s!"  (the equation of {V.E.T} terms holds exactly when its normalized form does, for any \
      positive values of the {V.E.p} references; every normalized coefficient is a number \
      times a dimensionless group; ",
    ["the equation itself (its terms and their units); that each scale is the size of its \
       quantity in the problem (for the normalized values to be of order one)",
      "for derivatives written as quantities: that their scales follow the chain rule \
       (∂u/∂x has the scale U/L)"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "pi-groups", check := checkPiGroups },
  { kind := "similitude", check := checkSimilitude },
  { kind := "normalized-equation", check := checkNormalizedEquation }]

end Englib.Cert.Kinds.CoreDimensional
