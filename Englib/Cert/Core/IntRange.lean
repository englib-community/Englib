/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Core.IntRange.Defs
public import Std.Data.HashMap

/-!
# Integer ranges and integer case tables (JSON)

Two certificate kinds over integer variables (`Englib.Core.IntRange`):

* `integer-ranges`: a computation on integers (nodes, each an operation on variables, constants
  and earlier nodes) where every node with a declared type or range stays in it, for every
  inputs within their ranges; state variables with a `next` node make it a loop, their ranges
  an invariant;
* `integer-cases`: a table of cases, each a box of integer conditions, has exactly one case at
  every point of the domain (no gap, no overlap).

```json
{ "kind": "integer-ranges",
  "variables": [ {"name": "error", "type": "int16"},
                 {"name": "sum", "low": -100000, "high": 100000, "next": "sum_next",
                  "initial": 0} ],
  "nodes": [ {"name": "p", "op": "mul", "args": ["error", 12], "type": "int32"},
             {"name": "sum_next", "op": "clamp", "args": ["s", -100000, 100000]},
             {"name": "s", "op": "add", "args": ["sum", "error"], "type": "int32"} ],
  "split": {"split": "error", "at": 0, "le": "leaf", "gt": "leaf"} }
```

A variable's range is its `type` (`int8` … `int64`, `uint8` … `uint64`, or any width such as
`int12`), its `low` and `high`, or the `values` of an enumeration (coded 0, 1, … in order); a
node's declared range is its `type`, its `low` and `high`, or both (all must hold). Arguments
are names of variables or nodes, or integers. The operations: `add`, `sub`, `mul`, `neg`, `min`,
`max`, `abs`, `div` and `rem` (by a positive integer, rounded toward zero), `shl` and `shr` (by
a number of bits; `shr` rounds down), `clamp` (to two integers), and `const` (with `value`).

```json
{ "kind": "integer-cases",
  "variables": [ {"name": "temperature", "low": -40, "high": 125} ],
  "cases": [ {"name": "cold", "when": [ {"variable": "temperature", "high": 4} ]},
             {"name": "normal", "when": [ {"variable": "temperature", "low": 5, "high": 60} ]},
             {"name": "hot", "when": [ {"variable": "temperature", "low": 61} ]} ],
  "split": {"split": "temperature", "at": 4, "le": "leaf",
            "gt": {"split": "temperature", "at": 60, "le": "leaf", "gt": "leaf"}} }
```

## Main definitions

* `Cert.verifyIntegerRangesJson`, `Cert.verifyIntegerCasesJson`.

## Main statements

* In `Englib.Cert.Core.IntRange.Meaning`: `Cert.VerifiedIntegerRanges.no_overflow`,
  `Cert.VerifiedIntegerRanges.loop`, `Cert.VerifiedIntegerCases.unique`.

## Tags

certificate, JSON, integer, overflow, range, type, interval, loop invariant, case table
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

open Englib.IntRange Englib.IntRange.Program

/-- A variable: its name, its range (`type`, `low` and `high`, or `values`), and for a state
variable the node giving its `next` value and its `initial` value. -/
structure IrVarLit where
  /-- The name. -/
  name : String
  /-- An integer type: `int8` … `int64`, `uint8` … `uint64`, or another width. -/
  type : Option String := none
  /-- The least value. -/
  low : Option Int := none
  /-- The greatest value. -/
  high : Option Int := none
  /-- The values of an enumeration. -/
  values : Option (Array String) := none
  /-- For a state variable: the node giving its value at the next pass. -/
  next : Option String := none
  /-- For a state variable: its value at the first pass (optional). -/
  initial : Option Json := none
  deriving FromJson, ToJson

/-- A node: an operation, its arguments, and optionally its declared range. -/
structure IrNodeLit where
  /-- The name. -/
  name : String
  /-- The operation. -/
  op : String
  /-- The arguments: names of variables or nodes, or integers. -/
  args : Option (Array Json) := none
  /-- The value of a `const`. -/
  value : Option Int := none
  /-- The type of the result. -/
  type : Option String := none
  /-- The least value claimed. -/
  low : Option Int := none
  /-- The greatest value claimed. -/
  high : Option Int := none
  deriving FromJson, ToJson

/-- Raw (untrusted) `integer-ranges` certificate. -/
structure IntegerRangesLit where
  /-- Must be `"integer-ranges"`. -/
  kind : String
  /-- The variables. -/
  variables : Array IrVarLit
  /-- The nodes. -/
  nodes : Array IrNodeLit
  /-- The tree of splits (absent: `"leaf"`). -/
  split : Option Json := none
  /-- A name for the computation (optional). -/
  name : Option String := none
  deriving FromJson, ToJson

/-- A condition of a case: the variable lies between `low` and `high` (either may be absent). -/
structure IcCondLit where
  /-- The variable. -/
  «variable» : String
  /-- The least value. -/
  low : Option Json := none
  /-- The greatest value. -/
  high : Option Json := none
  deriving FromJson, ToJson

/-- A case: a name and its conditions (absent: always). -/
structure IcCaseLit where
  /-- The name. -/
  name : Option String := none
  /-- The conditions, all of which must hold. -/
  «when» : Option (Array IcCondLit) := none
  deriving FromJson, ToJson

/-- Raw (untrusted) `integer-cases` certificate. -/
structure IntegerCasesLit where
  /-- Must be `"integer-cases"`. -/
  kind : String
  /-- The variables and their ranges (the domain). -/
  variables : Array IrVarLit
  /-- The cases. -/
  cases : Array IcCaseLit
  /-- The tree of splits (absent: `"leaf"`). -/
  split : Option Json := none
  /-- A name for the table (optional). -/
  name : Option String := none
  deriving FromJson, ToJson

/-- The range of an integer type named `intN` or `uintN` (two's complement for `intN`). -/
def irTypeRange (t : String) : Option (Int × Int) :=
  let width (s : String) : Option Nat := match s.toNat? with
    | some n => if n ≥ 1 then some n else none
    | none => none
  if t.startsWith "uint" then
    (width (t.drop 4).toString).map fun n => (0, (2 : Int) ^ n - 1)
  else if t.startsWith "int" then
    (width (t.drop 3).toString).map fun n => (-(2 : Int) ^ (n - 1), (2 : Int) ^ (n - 1) - 1)
  else none

/-- The range given by a type and a low and high end (all that are given must hold). -/
def irRange (what : String) (type : Option String) (low high : Option Int) :
    Except String (Option (Int × Int)) := do
  let fromType ← match type with
    | some t => match irTypeRange t with
      | some r => pure (some r)
      | none => throw s!"{what}.type: \"{t}\" is not intN or uintN"
    | none => pure none
  let r : Option (Int × Int) := match fromType, low, high with
    | none, none, none => none
    | some (a, b), l, h => some (max a (l.getD a), min b (h.getD b))
    | none, l, h => some (l.getD 0, h.getD 0)
  if fromType.isNone && (low.isSome != high.isSome) then
    throw s!"{what}: give both low and high, or a type"
  if let some (a, b) := r then
    if a > b then throw s!"{what}: the range {a}..{b} is empty"
  return r

/-- The variables: their index by name, and their ranges. -/
def irVariables (vars : Array IrVarLit) :
    Except String (Std.HashMap String Nat × Array (Int × Int)) := do
  let mut idx : Std.HashMap String Nat := {}
  let mut range : Array (Int × Int) := #[]
  for v in vars, x in [0:vars.size] do
    let w := s!"variables[{x}]"
    if idx.contains v.name then throw s!"{w}: \"{v.name}\" is listed twice"
    idx := idx.insert v.name x
    let r ← match v.values with
      | some vals =>
        if vals.isEmpty then throw s!"{w}.values: give at least one" else
        pure ((0 : Int), (vals.size - 1 : Int))
      | none => match ← irRange w v.type v.low v.high with
        | some r => pure r
        | none => throw s!"{w}: give a type, low and high, or values"
    range := range.push r
  return (idx, range)

/-- A value of variable `x`: an integer, or a value of its enumeration. -/
def irValue (vars : Array IrVarLit) (what : String) (x : Nat) (j : Json) : Except String Int := do
  let v := vars.getD x { name := "?" }
  match j, v.values with
  | .str s, some vals =>
    match vals.findIdx? (· == s) with
    | some k => pure k
    | none => throw s!"{what}: \"{s}\" is not a value of {v.name}"
  | j, _ => match j.getInt? with
    | .ok i => pure i
    | .error _ => throw s!"{what}: an integer or a value of the enumeration expected"

/-- Read a tree of splits. -/
partial def irSplit (vIdx : Std.HashMap String Nat) (vars : Array IrVarLit) (what : String)
    (j : Json) : Except String Split := do
  match j with
  | .null | .str "leaf" => return .leaf
  | _ => pure ()
  let x ← match j.getObjVal? "split" with
    | .ok (.str s) => match vIdx[s]? with
      | some x => pure x
      | none => throw s!"{what}.split: \"{s}\" is not a variable"
    | _ => throw s!"{what}: give \"leaf\", or \"split\", \"at\", \"le\" and \"gt\""
  let c ← irValue vars s!"{what}.at" x (j.getObjValD "at")
  return .split x c (← irSplit vIdx vars s!"{what}.le" (j.getObjValD "le"))
    (← irSplit vIdx vars s!"{what}.gt" (j.getObjValD "gt"))

/-- A piece of the values as text: `x = 0..100, y = 3`. -/
def irCellText (vars : Array IrVarLit) (b : Nat → Int × Int) : String :=
  ", ".intercalate <| (List.range vars.size).map fun x =>
    let v := vars.getD x { name := "?" }
    let shown (k : Int) : String := match v.values with
      | some vals => if 0 ≤ k then vals.getD k.toNat (toString k) else toString k
      | none => toString k
    if (b x).1 == (b x).2 then s!"{v.name} = {shown (b x).1}"
    else s!"{v.name} = {shown (b x).1}..{shown (b x).2}"

/-- A verified `integer-ranges` certificate. -/
structure VerifiedIntegerRanges where
  /-- The computation. -/
  P : Program
  /-- The tree of splits. -/
  t : Split
  /-- The initial values given, by variable. -/
  init : List (Nat × Int)
  /-- **Proof**: the check passes. -/
  ok : P.check t = true
  /-- **Proof**: the initial values are within their ranges. -/
  okInit : init.all (fun (x, k) => Program.sub (k, k) (P.rangeCell x)) = true

/-- The first failure of `leafOk` on the cell `b`, as a message. -/
def irLeafError (P : Program) (vars : Array IrVarLit) (label : Nat → String)
    (b : Nat → Int × Int) : Option String :=
  let iv := P.intervals b
  let piece := if vars.isEmpty then "" else s!", for {irCellText vars b}"
  let bad := (List.range P.ops.size).find? fun i => match P.bound.getD i none with
    | some q => !Program.sub (iv.getD i (0, 0)) q
    | none => false
  match bad with
  | some i =>
    let (lo, hi) := iv.getD i (0, 0)
    let (a, c) := (P.bound.getD i none).getD (0, 0)
    some s!"{label i} may reach {lo}..{hi}, outside its range {a}..{c}{piece}"
  | none => match P.next.toList.find? (fun (x, i) => !Program.sub (iv.getD i (0, 0))
      (P.rangeCell x)) with
    | some (x, i) =>
      let (lo, hi) := iv.getD i (0, 0)
      let (a, c) := P.rangeCell x
      some s!"the next value of {(vars.getD x { name := "?" }).name} ({label i}) may reach \
        {lo}..{hi}, outside its range {a}..{c}{piece}"
    | none => none

/-- The first leaf of the tree that fails, as a message. -/
def irSplitError (P : Program) (vars : Array IrVarLit) (label : Nat → String) :
    (Nat → Int × Int) → Split → Option String
  | b, .leaf => irLeafError P vars label b
  | b, .split x c le gt =>
    (irSplitError P vars label (setCell b x ((b x).1, min c (b x).2)) le).orElse fun _ =>
      irSplitError P vars label (setCell b x (max (c + 1) (b x).1, (b x).2)) gt

/-- Validate a raw `integer-ranges` certificate. -/
def verifyIntegerRanges (cert : IntegerRangesLit) : Except String VerifiedIntegerRanges := do
  unless cert.kind = "integer-ranges" do
    throw s!"kind: expected \"integer-ranges\", got \"{cert.kind}\""
  let (vIdx, range) ← irVariables cert.variables
  -- node names: user nodes get their places after reading all names
  let mut nIdx : Std.HashMap String Nat := {}
  for n in cert.nodes, i in [0:cert.nodes.size] do
    if nIdx.contains n.name || vIdx.contains n.name then
      throw s!"nodes[{i}]: \"{n.name}\" is already a variable or a node"
    nIdx := nIdx.insert n.name i
  -- ops: one per variable first, then constants as met, then the nodes in order
  let mut ops : Array Op := (Array.range range.size).map Op.var
  let mut bound : Array (Option (Int × Int)) := Array.replicate range.size none
  let mut labels : Array String := cert.variables.map fun v => s!"variable {v.name}"
  let mut place : Std.HashMap String Nat := {}
  for n in cert.nodes, i in [0:cert.nodes.size] do
    let w := s!"nodes[{i}]"
    let args : Array Json := n.args.getD #[]
    let mut refs : Array Nat := #[]
    let mut lits : Array Int := #[]
    for a in args, k in [0:args.size] do
      match a with
      | .str s =>
        if let some x := vIdx[s]? then refs := refs.push x
        else if let some p := place[s]? then refs := refs.push p
        else if nIdx.contains s then
          throw s!"{w}.args[{k}]: node \"{s}\" comes later (nodes are listed in order)"
        else throw s!"{w}.args[{k}]: \"{s}\" is not a variable or a node"
      | j => match j.getInt? with
        | .ok c => lits := lits.push c
        | .error _ => throw s!"{w}.args[{k}]: a name or an integer expected"
    -- integers among the operands of add … abs become constants
    let operands (count : Nat) : Except String (Array Nat × Array Op) := do
      if refs.size + lits.size != count || args.size != count then
        throw s!"{w}: {n.op} takes {count} arguments"
      let mut out : Array Nat := #[]
      let mut extra : Array Op := #[]
      let mut r := 0
      let mut l := 0
      for a in args do
        match (a : Json) with
        | .str _ => out := out.push refs[r]!; r := r + 1
        | _ =>
          out := out.push (ops.size + extra.size)
          extra := extra.push (.const lits[l]!)
          l := l + 1
      return (out, extra)
    let intArg (k : Nat) : Except String Int := match args[k]? with
      | some j => match j.getInt? with
        | .ok c => pure c
        | .error _ => throw s!"{w}.args[{k}]: an integer expected"
      | none => throw s!"{w}: {n.op} needs argument {k}"
    let ref1 : Except String Nat := match args[0]? with
      | some (Json.str _) => pure refs[0]!
      | _ => throw s!"{w}.args[0]: a name expected"
    let (extra, op) ← match n.op with
      | "const" => match n.value with
        | some c => pure (#[], Op.const c)
        | none => throw s!"{w}: const needs a value"
      | "add" | "sub" | "mul" | "min" | "max" => do
        let (o, e) ← operands 2
        let a := o[0]!
        let b := o[1]!
        pure (e, match n.op with
          | "add" => Op.add a b | "sub" => .sub a b | "mul" => .mul a b
          | "min" => .min a b | _ => .max a b)
      | "neg" | "abs" => do
        let (o, e) ← operands 1
        pure (e, if n.op == "neg" then Op.neg o[0]! else .abs o[0]!)
      | "div" | "rem" => do
        if args.size != 2 then throw s!"{w}: {n.op} takes a name and a positive integer"
        let a ← ref1
        let k ← intArg 1
        unless 0 < k do throw s!"{w}: {n.op} by {k}: the divisor must be positive"
        pure (#[], if n.op == "div" then Op.div a k else .rem a k)
      | "shl" | "shr" => do
        if args.size != 2 then throw s!"{w}: {n.op} takes a name and a number of bits"
        let a ← ref1
        let k ← intArg 1
        unless 0 ≤ k do throw s!"{w}: {n.op} by {k} bits"
        pure (#[], if n.op == "shl" then Op.shl a k.toNat else .shr a k.toNat)
      | "clamp" => do
        if args.size != 3 then throw s!"{w}: clamp takes a name and two integers"
        let a ← ref1
        let lo ← intArg 1
        let hi ← intArg 2
        unless lo ≤ hi do throw s!"{w}: clamp to {lo}..{hi}, an empty range"
        pure (#[], Op.clamp a lo hi)
      | o => throw s!"{w}.op: \"{o}\" is not an operation"
    for e in extra do
      ops := ops.push e
      bound := bound.push none
      labels := labels.push s!"a constant of node {n.name}"
    place := place.insert n.name ops.size
    ops := ops.push op
    bound := bound.push (← irRange w n.type n.low n.high)
    labels := labels.push s!"node {n.name}"
  -- state variables
  let mut next : Array (Nat × Nat) := #[]
  let mut init : List (Nat × Int) := []
  for v in cert.variables, x in [0:cert.variables.size] do
    if let some s := v.next then
      match place[s]? with
      | some p => next := next.push (x, p)
      | none => throw s!"variables[{x}].next: \"{s}\" is not a node"
    if let some j := v.initial then
      if v.next.isNone then throw s!"variables[{x}].initial: only a state variable (with next) \
        has an initial value"
      init := init ++ [(x, ← irValue cert.variables s!"variables[{x}].initial" x j)]
  let P : Program := ⟨range, ops, bound, next⟩
  let t ← irSplit vIdx cert.variables "split" (cert.split.getD .null)
  let label (i : Nat) : String := labels.getD i s!"node {i}"
  if hok : P.check t = true then
    if hi : init.all (fun (x, k) => Program.sub (k, k) (P.rangeCell x)) = true then
      return ⟨P, t, init, hok, hi⟩
    else
      let bad := init.find? (fun (x, k) => !Program.sub (k, k) (P.rangeCell x))
      let (x, k) := bad.getD (0, 0)
      throw s!"variables[{x}].initial: {k} is outside the range of {
        (cert.variables.getD x { name := "?" }).name}"
  else
    throw ((irSplitError P cert.variables label P.rangeCell t).getD "the check failed")

/-- `verifyIntegerRanges` of a certificate's JSON value. -/
def verifyIntegerRangesOfJson (j : Json) : Except String VerifiedIntegerRanges := do
  verifyIntegerRanges (← fromJson? (α := IntegerRangesLit) j)

/-- Parse a JSON string and `verifyIntegerRanges` it. -/
def verifyIntegerRangesJson (s : String) : Except String VerifiedIntegerRanges := do
  verifyIntegerRanges (← fromJson? (α := IntegerRangesLit) (← Json.parse s))

/-- A verified `integer-cases` certificate. -/
structure VerifiedIntegerCases where
  /-- The table. -/
  T : Table
  /-- The tree of splits. -/
  t : Split
  /-- **Proof**: the check passes. -/
  ok : T.check t = true

/-- The first leaf of the tree that fails, as a message. -/
def icSplitError (T : Table) (vars : Array IrVarLit) (caseName : Nat → String) :
    (Nat → Int × Int) → List Nat → Split → Option String
  | b, cand, .leaf =>
    match cand.filter (T.meets b) with
    | [] => some s!"no case applies at {irCellText vars fun x => ((b x).1, (b x).1)}: \
        the table has a gap"
    | [k] => if T.contains b k then none else
        some s!"the piece {irCellText vars b} is not inside case {caseName k}: split further"
    | k :: k' :: _ =>
      let p (x : Nat) : Int × Int :=
        let m := max (max (T.box k x).1 (T.box k' x).1) (b x).1
        (m, m)
      if T.meets p k && T.meets p k' then
        some s!"cases {caseName k} and {caseName k'} both apply at {irCellText vars p}: \
          they overlap"
      else some s!"cases {caseName k} and {caseName k'} both meet the piece \
        {irCellText vars b}: split further"
  | b, cand, .split x c le gt =>
    let cand' := cand.filter (T.meets b)
    (icSplitError T vars caseName (setCell b x ((b x).1, min c (b x).2)) cand' le).orElse
      fun _ => icSplitError T vars caseName (setCell b x (max (c + 1) (b x).1, (b x).2)) cand' gt

/-- Validate a raw `integer-cases` certificate. -/
def verifyIntegerCases (cert : IntegerCasesLit) : Except String VerifiedIntegerCases := do
  unless cert.kind = "integer-cases" do
    throw s!"kind: expected \"integer-cases\", got \"{cert.kind}\""
  let (vIdx, range) ← irVariables cert.variables
  let mut cases : Array (Array (Int × Int)) := #[]
  for c in cert.cases, k in [0:cert.cases.size] do
    let mut box := range
    let conds := c.when.getD #[]
    for d in conds, m in [0:conds.size] do
      let w := s!"cases[{k}].when[{m}]"
      let x ← match vIdx[d.variable]? with
        | some x => pure x
        | none => throw s!"{w}.variable: \"{d.variable}\" is not a variable"
      let (lo, hi) := box[x]!
      let lo ← match d.low with
        | some j => do pure (max lo (← irValue cert.variables s!"{w}.low" x j))
        | none => pure lo
      let hi ← match d.high with
        | some j => do pure (min hi (← irValue cert.variables s!"{w}.high" x j))
        | none => pure hi
      box := box.set! x (lo, hi)
    cases := cases.push box
  let T : Table := ⟨range, cases⟩
  let t ← irSplit vIdx cert.variables "split" (cert.split.getD .null)
  let caseName (k : Nat) : String := match (cert.cases[k]?).bind (·.name) with
    | some s => s!"{k} ({s})"
    | none => toString k
  if h : T.check t = true then return ⟨T, t, h⟩
  else
    throw ((icSplitError T cert.variables caseName T.rangeCell (List.range cases.size) t).getD
      "the check failed")

/-- `verifyIntegerCases` of a certificate's JSON value. -/
def verifyIntegerCasesOfJson (j : Json) : Except String VerifiedIntegerCases := do
  verifyIntegerCases (← fromJson? (α := IntegerCasesLit) j)

/-- Parse a JSON string and `verifyIntegerCases` it. -/
def verifyIntegerCasesJson (s : String) : Except String VerifiedIntegerCases := do
  verifyIntegerCases (← fromJson? (α := IntegerCasesLit) (← Json.parse s))

/-- The number of leaves of a tree. -/
def irLeaves : Split → Nat
  | .leaf => 1
  | .split _ _ le gt => irLeaves le + irLeaves gt

/-- `1 piece`, `n pieces`. -/
def irPieces (t : Split) : String :=
  if irLeaves t == 1 then "1 piece" else s!"{irLeaves t} pieces"

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CoreIntRange

open Englib.Run Englib.Cert

/-- Checks `integer-ranges` certificates. -/
def checkIntegerRanges : KindCheck := .json fun j => do
  let V ← verifyIntegerRangesOfJson j
  let loop := if V.P.next.isEmpty then "" else
    s!", at every pass of the loop ({V.P.next.size} state variables)"
  pure ("no overflow",
    s!"  (every declared range holds for all inputs within their ranges{loop}; \
      {V.P.ops.size} nodes, {irPieces V.t}; ",
    ["the computation is the one given: that it is the code, with the type of each operation as \
       the language computes it, is not checked"])

/-- Checks `integer-cases` certificates. -/
def checkIntegerCases : KindCheck := .json fun j => do
  let V ← verifyIntegerCasesOfJson j
  pure ("exactly one case",
    s!"  (no gap and no overlap at any integer point of the domain; {V.T.cases.size} cases, \
      {irPieces V.t}; ",
    ["the cases are those given: that they are the rule or the code is not checked"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "integer-ranges", check := checkIntegerRanges },
  { kind := "integer-cases", check := checkIntegerCases }]

end Englib.Cert.Kinds.CoreIntRange
