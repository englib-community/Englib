/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.NeuralNetFloat
public import Englib.Core.TreeEnsemble.Defs

/-!
# Certificates: claims on ensembles of decision trees over a box of inputs (JSON)

A `tree-ensemble-proof` certificate holds a decision tree, a random forest or a gradient-boosted
ensemble, a box of inputs, and what its outputs do on the whole box: linear claims, one output
always above another, and trends (`Englib.Core.TreeEnsemble`).

```json
{ "kind": "tree-ensemble-proof",
  "comparison": "<",
  "cuts": [ [0.5, 1.5], [20] ],
  "base": [0.5],
  "trees": [ { "nodes": [[0, 1], [1, 0, 1], -0.25, 0.5, 1] }, ... ],
  "inputLow": [0, null], "inputHigh": [1, 30],
  "claims": [ { "objective": [1], "bound": 2, "proof": [[0, 0], 0, 0] } ],
  "trends": [ { "input": 1, "direction": "down", "eachTree": true } ] }
```

* `cuts` lists the thresholds of each input, increasing. An input goes left when it is `<` (or
  `<=`, as `comparison` says) the threshold.
* A tree lists its `nodes` in preorder (a node, its left subtree, its right subtree): a test is
  `[input, cut]`, with the number of the threshold in `cuts`, or `[input, cut, 1]` when a missing
  value goes left (right otherwise); a leaf is its value. `output` names the output it adds to (0 by
  default).
* Output `c` is `(base[c] + Σ leaves) / divisor` (`divisor` is 1 by default). `baseError` bounds
  how far the program's base values may be from `base` (0 by default).
* `inputLow`, `inputHigh`: the box; `null` for no bound. `mayBeMissing` and `alwaysMissing` list
  inputs that may be, or are, missing.
* `format`: the program adds in this floating-point format, in any order (exact arithmetic
  without it). `subnormals`: `"flush"` if it may flush them to zero.
* `inputFormat`: the program rounds the inputs to this format first; the ends of the box must be
  numbers of it.
* A claim is `objective · output ≤ bound` (`<` if `strict`), or `above: [a, b]`: output `a` is
  greater than output `b` by more than `margin` (0 by default). Its `proof` lists a tree of splits
  of the box in preorder: a split `[input, cut]` (`[input, cut, 1]`: missing values on the left)
  followed by its two sides, or `0`, a leaf, where the sum of the largest reachable leaves of the
  trees is small enough. Without `proof`, a single leaf.
* A trend says that raising `input` never lowers (`"up"`) or raises (`"down"`) `output` (or
  `objective · output`), the other inputs unchanged. `proofs` lists the cuts whose step needs
  splits, `{"cut": k, "proof": [...]}`. With `eachTree`, each tree alone must follow the trend, and
  no proof is needed. `tolerance` leaves room for rounding when `format` is given.

## Main definitions

* `Cert.TreeEnsembleLit`, `Cert.VerifiedTreeEnsemble`, `Cert.verifyTreeEnsembleJson`.

## Main statements

In `Englib.Cert.Core.TreeEnsemble.Meaning`:

* `Cert.VerifiedTreeEnsemble.claims_hold`: **every input of the box meets every claim**, for the
  program as run.
* `Cert.VerifiedTreeEnsemble.trends_hold`, `Cert.VerifiedTreeEnsemble.trends_run`: **every
  trend**, in exact arithmetic and as run.

## Tags

certificate, JSON, decision tree, random forest, gradient boosting, monotonicity
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

open Englib.TreeEnsemble

/-- A tree: its output and its nodes, in preorder. -/
structure EnsembleTreeLit where
  /-- The output it adds to (default 0). -/
  output : Option Nat := none
  /-- Its nodes in preorder: `[input, cut]`, `[input, cut, 1]`, or the value of a leaf. -/
  nodes : Array Json
  deriving FromJson, ToJson

/-- A claim, with its proof. -/
structure EnsembleClaimLit where
  /-- The weights of the outputs. -/
  objective : Option (Array RatLit) := none
  /-- The bound. -/
  bound : Option RatLit := none
  /-- Whether the inequality is strict, `<` (default false). -/
  strict : Option Bool := none
  /-- In place of the three above: `[a, b]`, output `a` is above output `b`. -/
  above : Option (Array Nat) := none
  /-- By more than this (default 0). -/
  margin : Option RatLit := none
  /-- The splits, in preorder (default: one leaf). -/
  proof : Option (Array Json) := none
  deriving FromJson, ToJson

/-- The proof of one step of a trend. -/
structure EnsembleStepLit where
  /-- The number of the cut that the input passes. -/
  cut : Nat
  /-- The splits, in preorder. -/
  proof : Array Json
  deriving FromJson, ToJson

/-- A trend. -/
structure EnsembleTrendLit where
  /-- The input that rises. -/
  input : Nat
  /-- The output (default 0). -/
  output : Option Nat := none
  /-- In place of `output`: the weights of the outputs. -/
  objective : Option (Array RatLit) := none
  /-- `"up"`: never lower; `"down"`: never higher. -/
  direction : String
  /-- The room for rounding (default 0). -/
  tolerance : Option RatLit := none
  /-- Whether each tree alone follows the trend (default false). -/
  eachTree : Option Bool := none
  /-- The proofs of the steps that need splits. -/
  proofs : Option (Array EnsembleStepLit) := none
  deriving FromJson, ToJson

/-- Raw (untrusted) `tree-ensemble-proof` certificate. -/
structure TreeEnsembleLit where
  /-- Must be `"tree-ensemble-proof"`. -/
  kind : String
  /-- How inputs are compared with cuts: `"<"` or `"<="` (then left). -/
  comparison : String
  /-- The cuts of each input, increasing. -/
  cuts : Array (Array RatLit)
  /-- The base value of each output. -/
  base : Array RatLit
  /-- How far each base value of the program may be from `base` (default 0). -/
  baseError : Option (Array RatLit) := none
  /-- What the sums are divided by (default 1). -/
  divisor : Option Nat := none
  /-- The trees. -/
  trees : Array EnsembleTreeLit
  /-- Lower ends of the input box (`null`: none). -/
  inputLow : Array (Option RatLit)
  /-- Upper ends of the input box (`null`: none). -/
  inputHigh : Array (Option RatLit)
  /-- The inputs that may be missing. -/
  mayBeMissing : Option (Array Nat) := none
  /-- The inputs that are always missing. -/
  alwaysMissing : Option (Array Nat) := none
  /-- The format the inputs are rounded to before the trees read them. -/
  inputFormat : Option String := none
  /-- The format of the sums (default: exact arithmetic). -/
  format : Option String := none
  /-- `"flush"` if subnormal results may be flushed to zero; `"keep"` (the default) if not. -/
  subnormals : Option String := none
  /-- The claims. -/
  claims : Option (Array EnsembleClaimLit) := none
  /-- The trends. -/
  trends : Option (Array EnsembleTrendLit) := none
  /-- A name for the model (optional). -/
  name : Option String := none
  deriving FromJson, ToJson

/-- The ends of the box are finite numbers of the format `B` (rounding leaves them unchanged). -/
def endsIn (B : Float.Binary) (box : Array Range) : Bool :=
  decide (1 ≤ B.p) && box.all fun r =>
    let ok (q : Rat) := decide (B.roundRaw q = q) && decide (Float.qabs q ≤ B.maxFinite)
    r.lo.all ok && r.hi.all ok

/-- A verified `tree-ensemble-proof` certificate. -/
structure VerifiedTreeEnsemble where
  /-- The ensemble. -/
  M : Model
  /-- The rounding model of the sums (`none`: exact arithmetic). -/
  F : Option Float.Fmt
  /-- Bounds of the errors of the base values. -/
  e : Array Rat
  /-- The box. -/
  box : Array Range
  /-- Bounds of the errors of the outputs as run, computed by the checker. -/
  errs : Array Rat
  /-- The claims. -/
  claims : List Claim
  /-- The trends. -/
  trends : List Trend
  /-- The format the inputs are rounded to first. -/
  inFmt : Option Float.Binary
  /-- **Proof**: every check passes. -/
  ok : M.check F e box errs claims trends = true
  /-- **Proof**: the ends of the box are numbers of the format of the inputs. -/
  ends : inFmt.all (endsIn · box) = true

/-! ### Reading -/

/-- An entry `[input, cut]` or `[input, cut, 1]` of a preorder list; `none` if it is not an array. -/
def readTest (what : String) (j : Json) : Except String (Option (Nat × Nat × Bool)) :=
  match j with
  | .arr a => do
    let ns ← (a.mapM (fromJson? (α := Nat))).mapError (s!"{what}: " ++ ·)
    match ns.toList with
    | [i, k] => pure (some (i, k, false))
    | [i, k, 0] => pure (some (i, k, false))
    | [i, k, 1] => pure (some (i, k, true))
    | _ => throw s!"{what}: give [input, cut] or [input, cut, 1] (missing values go left)"
  | _ => pure none

/-- A tree from its preorder list, read from its end: the subtrees read and not yet used are kept on
a stack. -/
def readPreorder {α : Type} (what : String) (nodes : Array Json) (leaf : Json → Except String α)
    (node : Nat → Nat → Bool → α → α → α) : Except String α := do
  let mut stack : List α := []
  for r in [0:nodes.size] do
    let i := nodes.size - 1 - r
    let j := nodes.getD i .null
    match ← readTest s!"{what}[{i}]" j with
    | none => stack := (← (leaf j).mapError (s!"{what}[{i}]: " ++ ·)) :: stack
    | some (a, k, ml) =>
      match stack with
      | x :: y :: rest => stack := node a k ml x y :: rest
      | _ => throw s!"{what}[{i}]: a test must be followed by its two sides"
  match stack with
  | [t] => pure t
  | [] => throw s!"{what}: empty"
  | _ => throw s!"{what}: nodes after the end of the tree"

/-- The value of a leaf. -/
def readLeaf (j : Json) : Except String Tree := do
  let r ← RatLit.fromJson? j
  if r.den = 0 then throw "zero denominator"
  pure (.leaf r.toRat)

/-- A proof by splits (one leaf if it is not given). -/
def readSplits (what : String) (nodes : Option (Array Json)) : Except String Splits :=
  match nodes with
  | none => pure .leaf
  | some a => readPreorder what a (fun j => do
      let n ← fromJson? (α := Nat) j
      unless n = 0 do throw "a leaf of a proof is 0"
      pure .leaf) .split

/-- A vector of the certificate with one entry per output. -/
def readWeights (what : String) (a : Array RatLit) (n : Nat) : Except String (Array Rat) := do
  checkVector what a n
  pure (a.map RatLit.toRat)

/-- The weights that select output `c` with the weight `s`. -/
def unitWeights (n c : Nat) (s : Rat) : Array Rat := (Array.replicate n 0).set! c s

/-- Read a claim, for `n` outputs. -/
def readClaim (what : String) (n : Nat) (c : EnsembleClaimLit) : Except String Claim := do
  let p ← readSplits s!"{what}.proof" c.proof
  match c.objective, c.bound, c.above with
  | some w, some b, none =>
    if c.margin.isSome then throw s!"{what}.margin: it goes with above"
    checkVector s!"{what}.bound" #[b] 1
    pure ⟨← readWeights s!"{what}.objective" w n, b.toRat, c.strict.getD false, p⟩
  | none, none, some ab =>
    if c.strict.isSome then throw s!"{what}.strict: above is strict already"
    let m := c.margin.getD ⟨0, 1⟩
    checkVector s!"{what}.margin" #[m] 1
    match ab.toList with
    | [a, b] =>
      unless a < n && b < n && a != b do
        throw s!"{what}.above: give two different outputs, from 0 to {n - 1}"
      pure ⟨(unitWeights n a (-1)).set! b 1, -m.toRat, true, p⟩
    | _ => throw s!"{what}.above: give [a, b], output a above output b"
  | _, _, _ => throw s!"{what}: give objective and bound, or above"

/-- Read a trend, for `n` outputs and the box `box`. -/
def readTrend (what : String) (n : Nat) (box : Array Range) (t : EnsembleTrendLit) :
    Except String Trend := do
  let some r := box[t.input]? | throw s!"{what}.input: the inputs are 0 to {box.size - 1}"
  if r.miss = .always then throw s!"{what}.input: input {t.input} is always missing"
  let s : Rat ← match t.direction with
    | "up" => pure 1
    | "down" => pure (-1)
    | d => throw s!"{what}.direction: \"up\" or \"down\", not \"{d}\""
  let w ← match t.output, t.objective with
    | some _, some _ => throw s!"{what}: give output or objective, not both"
    | none, some w => do pure ((← readWeights s!"{what}.objective" w n).map (s * ·))
    | c, none => do
      unless c.getD 0 < n do throw s!"{what}.output: the outputs are 0 to {n - 1}"
      pure (unitWeights n (c.getD 0) s)
  let tol := t.tolerance.getD ⟨0, 1⟩
  checkVector s!"{what}.tolerance" #[tol] 1
  let each := t.eachTree.getD false
  let ps := (t.proofs.getD #[]).toList.zipIdx
  if each && (t.tolerance.isSome || t.proofs.isSome) then
    throw s!"{what}: eachTree needs no proofs and no tolerance"
  let proofs ← ps.mapM fun (q, i) => do
    pure (q.cut, ← readSplits s!"{what}.proofs[{i}].proof" (some q.proof))
  pure ⟨t.input, w, tol.toRat, each, proofs⟩

/-! ### Messages -/

/-- One side of a cut in words. -/
def cutText (M : Model) (j k : Nat) (left : Bool) : String :=
  let q := (M.cuts.getD j #[])[k]?
  let v := match q with
    | some q => showShort q
    | none => s!"cut {k}"
  let op := match M.law, left with
    | .lt, true => "<"
    | .lt, false => "≥"
    | .le, true => "≤"
    | .le, false => ">"
  s!"input {j} {op} {v}"

/-- The first place where a proof by splits fails: the way to it, and the bound of the leaf there
(`none` if a split names an input that does not exist). -/
def failsAt (M : Model) : Splits → Array Dom → List ITree → Nat → Nat → List String →
    Option (List String × Option Nat)
  | .leaf, _, ts, acc, b, path =>
    let s := topSum ts acc
    if s ≤ b then none else some (path.reverse, some s)
  | .split j k ml p q, B, ts, acc, b, path =>
    match B[j]? with
    | none => some (path.reverse, none)
    | some d =>
      let dl := d.left k ml
      let dr := d.right k ml
      let tl := cutAll j dl ts acc
      match failsAt M p (B.set! j dl) tl.1 tl.2 b (cutText M j k true :: path) with
      | some r => some r
      | none =>
        let tr := cutAll j dr ts acc
        failsAt M q (B.set! j dr) tr.1 tr.2 b (cutText M j k false :: path)

/-- Why `boundOk` fails. -/
def boundWhy (M : Model) (S : Nat) (B : Array Dom) (ts : List (Rat × Tree)) (β : Rat)
    (strict : Bool) (p : Splits) : String :=
  let q := toIs S ts
  let b := units S β strict - q.2
  match failsAt M p B q.1 0 b.toNat [] with
  | some (_, none) => "the proof splits an input that does not exist"
  | r =>
    let (path, s) := match r with
      | some (path, some s) => (path, (s : Int))
      | _ => ([], (topSum q.1 0 : Int))
    let place := if path.isEmpty then "on the whole box" else
      s!"where {", ".intercalate path}"
    let sum := ((s + q.2 : Int) : Rat) / (S : Rat)
    notProved s!"{place}, the largest leaves that can be reached add up to {showShort sum}, and \
      the claim leaves room for {if strict then "less than " else ""}{showShort β}: split more, or \
      the claim is false"

/-- Why a trend fails. -/
def trendWhy (M : Model) (B : Array Dom) (ts : List (Nat × Tree)) (errs : Array Rat)
    (T : Trend) : String := Id.run do
  let s := 2 * slack T.w errs
  if !T.each && decide (T.tol < s) then
    return notProved s!"tolerance: two computed outputs may be wrong by {showShort s} together, \
      above the tolerance {showShort T.tol}"
  let ws := weigh M.divisor T.w ts
  let d := B.getD T.j default
  for m in [d.lo:d.hi] do
    let how := T.how m
    unless stepOk B T.j ws m how do
      let place := s!"where input {T.j} passes its cut {m}, {match (M.cuts.getD T.j #[])[m]? with
        | some q => showShort q
        | none => "?"}"
      match how with
      | none =>
        return notProved s!"{place}, a tree alone goes the wrong way: the trend of the sum may \
          still hold (then prove it without eachTree)"
      | some p =>
        let ds := steps B T.j m ws
        return (s!"{place}: " |> fun a =>
          let w := boundWhy M (unitFor true ds) B ds 0 false p
          if w.startsWith notProvedPrefix then
            notProved (a ++ (w.drop notProvedPrefix.length).copy) else a ++ w)
  return "the check failed"

/-! ### The check -/

/-- The box of the certificate, for `n` inputs. -/
def readBox (c : TreeEnsembleLit) (n : Nat) : Except String (Array Range) := do
  unless c.inputLow.size = n do
    throw s!"inputLow: expected {n} entries (one per input of cuts), got {c.inputLow.size}"
  unless c.inputHigh.size = n do
    throw s!"inputHigh: expected {n} entries (one per input of cuts), got {c.inputHigh.size}"
  let may := c.mayBeMissing.getD #[]
  let always := c.alwaysMissing.getD #[]
  if let some j := may.find? (n ≤ ·) then throw s!"mayBeMissing: there is no input {j}"
  if let some j := always.find? (n ≤ ·) then throw s!"alwaysMissing: there is no input {j}"
  if let some j := always.find? may.contains then
    throw s!"alwaysMissing: input {j} is in mayBeMissing too"
  let mut box : Array Range := #[]
  for a in c.inputLow, b in c.inputHigh, j in [0:n] do
    if let some a := a then checkVector s!"inputLow[{j}]" #[a] 1
    if let some b := b then checkVector s!"inputHigh[{j}]" #[b] 1
    let lo := a.map RatLit.toRat
    let hi := b.map RatLit.toRat
    if let (some l, some h) := (lo, hi) then
      unless l ≤ h do throw s!"inputHigh[{j}]: {showShort h} is below inputLow[{j}]"
    let miss : Missing := if always.contains j then .always
      else if may.contains j then .may else .never
    box := box.push ⟨lo, hi, miss⟩
  return box

/-- The ensemble of the certificate. -/
def readModel (c : TreeEnsembleLit) : Except String Model := do
  let law ← match c.comparison with
    | "<" => pure Law.lt
    | "<=" => pure Law.le
    | s => throw s!"comparison: \"<\" or \"<=\", not \"{s}\""
  let mut cuts : Array (Array Rat) := #[]
  for cs in c.cuts, j in [0:c.cuts.size] do
    checkVector s!"cuts[{j}]" cs cs.size
    let q := cs.map RatLit.toRat
    unless increasing q.toList do throw s!"cuts[{j}]: give the thresholds in increasing order"
    cuts := cuts.push q
  let nOut := c.base.size
  unless 0 < nOut do throw "base: at least one output"
  let base ← readWeights "base" c.base nOut
  let D := c.divisor.getD 1
  unless 0 < D do throw "divisor: at least 1"
  let mut trees : List (Nat × Tree) := []
  for r in [0:c.trees.size] do
    let i := c.trees.size - 1 - r
    let some T := c.trees[i]? | throw "trees"
    let o := T.output.getD 0
    unless o < nOut do throw s!"trees[{i}].output: the outputs are 0 to {nOut - 1}"
    let t ← readPreorder s!"trees[{i}].nodes" T.nodes readLeaf .node
    unless t.ok cuts do
      throw s!"trees[{i}].nodes: a test names an input or a cut that cuts does not have"
    trees := (o, t) :: trees
  return ⟨law, cuts, base, D, trees⟩

/-- Validate a raw `tree-ensemble-proof` certificate. -/
def verifyTreeEnsemble (c : TreeEnsembleLit) : Except String VerifiedTreeEnsemble := do
  unless c.kind = "tree-ensemble-proof" do
    throw s!"kind: expected \"tree-ensemble-proof\", got \"{c.kind}\""
  let M ← readModel c
  let nOut := M.base.size
  let e ← match c.baseError with
    | none => pure (Array.replicate nOut 0)
    | some e => readWeights "baseError" e nOut
  if e.any (decide <| · < 0) then throw "baseError: at least 0"
  let box ← readBox c M.cuts.size
  let flush ← match c.subnormals with
    | none | some "keep" => pure false
    | some "flush" => pure true
    | some x => throw s!"subnormals: expected \"keep\" or \"flush\", got \"{x}\""
  let F ← match c.format with
    | none =>
      if c.subnormals.isSome then throw "subnormals: it goes with format"
      pure none
    | some s => match fmtOfName flush s with
      | some F => pure (some F)
      | none => throw s!"format: unknown format \"{s}\" (binary16, binary32, binary64, ...)"
  let inFmt ← match c.inputFormat with
    | none => pure none
    | some s => match Float.Binary.ofName s with
      | some B => pure (some B)
      | none => throw s!"inputFormat: unknown format \"{s}\" (binary16, binary32, binary64, ...)"
  let cls := (c.claims.getD #[]).toList.zipIdx
  let trs := (c.trends.getD #[]).toList.zipIdx
  if cls.isEmpty && trs.isEmpty then throw "claims, trends: give at least one"
  let claims ← cls.mapM fun (q, i) => readClaim s!"claims[{i}]" nOut q
  let trends ← trs.mapM fun (q, i) => readTrend s!"trends[{i}]" nOut box q
  if h1 : inFmt.all (endsIn · box) = true then
    let B := doms M box
    let ts := M.pruned B
    let some errs := (errors F M e ts).mapM id
      | throw "format: a sum may overflow, or it has too many terms for this format"
    let errs := errs.toArray
    if h2 : M.check F e box errs claims trends = true then
      return ⟨M, F, e, box, errs, claims, trends, inFmt, h2, h1⟩
    else
      for C in claims, i in [0:claims.length] do
        unless C.ok M B ts errs do
          let ws := weigh M.divisor C.w ts
          let w := boundWhy M (unitFor false ws) B ws (room M errs C.w C.bound) C.strict C.proof
          throw (if w.startsWith notProvedPrefix then
            notProved s!"claims[{i}]: {(w.drop notProvedPrefix.length).copy}"
            else s!"claims[{i}]: {w}")
      for T in trends, i in [0:trends.length] do
        unless T.ok B M.divisor ts errs do
          let w := trendWhy M B ts errs T
          throw (if w.startsWith notProvedPrefix then
            notProved s!"trends[{i}]: {(w.drop notProvedPrefix.length).copy}"
            else s!"trends[{i}]: {w}")
      throw "the check failed"
  else
    throw "inputLow, inputHigh: with inputFormat, the ends of the box must be numbers of that \
      format (round them outwards)"

/-- `verifyTreeEnsemble` of a certificate's JSON value. -/
def verifyTreeEnsembleOfJson (j : Json) : Except String VerifiedTreeEnsemble := do
  let cert ← fromJson? (α := TreeEnsembleLit) j
  verifyTreeEnsemble cert

/-- Parse a JSON string and `verifyTreeEnsemble` it. -/
def verifyTreeEnsembleJson (s : String) : Except String VerifiedTreeEnsemble := do
  let j ← Json.parse s
  verifyTreeEnsembleOfJson j

/-- The number of leaves of a proof by splits. -/
def splitLeaves : Splits → Nat
  | .leaf => 1
  | .split _ _ _ p q => splitLeaves p + splitLeaves q

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CoreTreeEnsemble

open Englib.Run Englib.Cert Englib.TreeEnsemble

/-- Checks `tree-ensemble-proof` certificates. -/
def checkTreeEnsemble : KindCheck := .json fun j => do
  let V ← verifyTreeEnsembleOfJson j
  let format ← getOpt j "format" (none : Option String)
  let inputFormat ← getOpt j "inputFormat" (none : Option String)
  let nC := V.claims.length
  let nT := V.trends.length
  let each := (V.trends.filter (·.each)).length
  let leaves := V.claims.foldl (fun n C => n + splitLeaves C.proof) 0 +
    V.trends.foldl (fun n T => T.proofs.foldl (fun n p => n + splitLeaves p.2) n) 0
  let plural (n : Nat) (s : String) := s!"{n} {s}{if n = 1 then "" else "s"}"
  let what := " and ".intercalate ((if nC = 0 then [] else [plural nC "claim"]) ++
    (if nT = 0 then [] else [plural nT "trend"]))
  let run := match format with
    | none => "exact arithmetic"
    | some f => s!"sums in {f}, any order"
  let arith := match format with
    | none => "the sums in exact arithmetic: a program rounds, give `format` to cover it"
    | some f => s!"the program adds the base value and the leaves to nearest in {f}" ++
        (if V.M.divisor = 1 then "" else ", and rounds the quotient by the divisor")
  let inputs := match inputFormat with
    | none => "the program compares each input exactly as given (it does not round it first)"
    | some f => s!"the program rounds each input to nearest in {f}, then compares exactly"
  pure ("proved",
    s!"  ({what} for every input in the box; {plural V.M.trees.length "tree"}, \
      {run}{if leaves = 0 then "" else ", " ++ plural leaves "case"}; ",
    [arith, inputs] ++
    (if each = 0 then [] else ["the trends of each tree alone hold as run, with no tolerance, for a \
      program that adds the trees in one fixed order with a monotone rounding"]) ++
    (if V.e.any (decide <| 0 < ·) then ["the base values of the program are within `baseError`"]
      else []) ++
    ["the trees are those of the deployed model (the checker trusts them)",
      "the outputs are the sums, before any link function (sigmoid, softmax, exponential)",
      "whether the model is accurate is a validation question"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "tree-ensemble-proof", check := checkTreeEnsemble,
    help := "  kind = tree-ensemble-proof: a decision tree, random forest or boosted ensemble\n" ++
      "    meets linear claims, keeps one output above another, or follows trends, for every\n" ++
      "    input of a box, by splits of the box\n" }]

end Englib.Cert.Kinds.CoreTreeEnsemble
