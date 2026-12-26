/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.NeuralNetVnnlib
public import Englib.Core.NeuralNet.Onnx.Defs
public import Std.Data.HashMap.Basic

/-!
# Reading VNN-LIB queries, versions 1 and 2.0

Version 2.0 of VNN-LIB (Roy, Antony, Gimelli and Daggitt, "VNN-LIB 2.0: Rigorous Foundations for
Neural Network Verification", arXiv:2605.07451, Figure 3) declares the networks of a query, each
with its inputs, outputs and inner tensors, and then asserts formulas on the entries of these
tensors: 
```smt2
(vnnlib-version <2.0>)
(declare-network f (declare-input X real [1,2]) (declare-output Y real [1]))
(assert (<= X[0,1] 0.5))
(assert (>= Y[0] 1.0))
```

`readQuery` reads it, or a text of version 1 (`Cert.parseVnnlib`), as networks declared and formulas
on two vectors: the entries of all the inputs, network by network, and the entries of the other
tensors, for each network its inner tensors, then its outputs.

What is checked (section 4 of the paper): names are given once; `equal-to` and `isomorphic-to` name
an earlier network without such a statement of its own; a variable has as many indices as its tensor
has dimensions, each within them; the element type is the same everywhere. The types taken are
`real`, and `float16`, `float32`, `float64` and `bfloat16`, for which the caller must say that the
values are taken over the real numbers.

## Main definitions

* `Cert.readQuery`, `Cert.Query2`.
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

open Englib.NeuralNet.Vnnlib Englib.NeuralNet.Onnx

/-- A tensor of a network declaration. -/
structure TensorDecl where
  /-- Its name in the query. -/
  name : String
  /-- Its shape. -/
  shape : List Nat
  /-- For an inner tensor (`declare-hidden`), its name in the ONNX file. -/
  onnx : Option String := none
  deriving Inhabited

/-- A network declaration. -/
structure NetDecl where
  /-- Its name in the query (empty in version 1). -/
  name : String
  /-- The network that it is equal to (`true`), or isomorphic to (`false`). -/
  same : Option (Bool × String) := none
  /-- Its inputs, in order; `none` when the query does not give their shapes (version 1). -/
  inputs : Option (List TensorDecl) := none
  /-- Its inner tensors and its outputs, in the order of the entries `Y`; `none` in version 1. -/
  values : Option (List TensorDecl) := none
  deriving Inhabited

/-- A query as read. -/
structure Query2 where
  /-- The networks. -/
  nets : List NetDecl
  /-- The number of entries of all the inputs. -/
  n : Nat
  /-- The number of entries of all the inner tensors and outputs. -/
  m : Nat
  /-- Whether the element types are `real` (as always in version 1). -/
  real : Bool
  /-- The assertions, with the line of each. -/
  asserts : List (Nat × Formula)
  deriving Inhabited

/-- Names of version 2.0: a letter, then letters, digits and `_`. -/
def isName (w : String) : Bool :=
  match w.toList with
  | c :: cs => c.isAlpha && cs.all fun d => d.isAlphanum || d == '_'
  | [] => false

/-- The numbers of a list in square brackets, as `sexps` gives it (without spaces). -/
def readIndices (l : Nat) (w : String) : Except String (List Nat) := do
  let body := (w.toList.drop 1).dropLast
  if !w.startsWith "[" then throw s!"property, line {l}: a list in square brackets is expected"
  if body.isEmpty then return []
  ((String.ofList body).splitOn ",").mapM fun d =>
    match d.toNat? with
    | some n => return n
    | none => throw s!"property, line {l}: the list {w.take 40}"

/-- In a list, join each name to the indices after it; `f` is applied to the other elements. -/
def joinWith (f : Sexp → Sexp) : List Sexp → List Sexp
  | .sym l a :: .sym k b :: r =>
    if b.startsWith "[" && isName a then .sym l (a ++ b) :: joinWith f r
    else .sym l a :: joinWith f (.sym k b :: r)
  | e :: r => f e :: joinWith f r
  | [] => []

/-- Join each name to the indices after it, as one symbol, at every depth. -/
partial def joinIndices : Sexp → Sexp
  | .sym l w => .sym l w
  | .list l items => .list l (joinWith joinIndices items)

/-- What a name stands for: whether it is a value (else an input), where its entries start, and its
shape. -/
abbrev Names := Std.HashMap String (Bool × Nat × List Nat)

/-- The position of an entry of a tensor of shape `s`, if the indices are as many as the dimensions
and within them. -/
def entryOf : List Nat → List Nat → Option Nat
  | [], [] => some 0
  | d :: s, i :: is => if i < d then (entryOf s is).map (i * card s + ·) else none
  | _, _ => none

/-- The variable of a word: a name with its indices (none for a scalar). -/
def Names.var (ns : Names) (w : String) : Option Term := do
  let cs := w.toList
  let name := String.ofList (cs.takeWhile (· != '['))
  let rest := String.ofList (cs.dropWhile (· != '['))
  let (out, off, s) ← ns[name]?
  let is ← if rest.isEmpty then some [] else (readIndices 0 rest).toOption
  let k ← entryOf s is
  return if out then .out (off + k) else .inp (off + k)

/-- The element types that are floating-point types of ONNX. -/
def floatNames : List String := ["float16", "float32", "float64", "bfloat16"]

/-- A `declare-input`, `declare-hidden` or `declare-output`: its element type and the tensor. -/
def readTensorDecl (e : Sexp) : Except String (String × String × TensorDecl) := do
  let .list l (.sym _ cmd :: .sym _ name :: .sym _ ty :: .sym k shape :: rest) := e
    | throw s!"property, line {e.line}: (declare-… NAME TYPE [SHAPE]) is expected"
  let hidden := cmd == "declare-hidden"
  let onnx ← match hidden, rest with
    | false, [] => pure none
    | true, [.sym _ s] =>
      if s.startsWith "\"" && !s.contains '\\' then
        pure (some (String.ofList (s.toList.drop 1).dropLast))
      else throw s!"property, line {l}: the name of a tensor of the ONNX file, in quotes, \
        is expected"
    | _, _ => throw s!"property, line {l}: {cmd} NAME TYPE [SHAPE]\
        {if hidden then " \"ONNX NAME\"" else ""} is expected"
  unless isName name do throw s!"property, line {l}: the name {name.take 40}"
  let s ← readIndices k shape
  unless s.all (0 < ·) do throw s!"property, line {l}: a dimension 0"
  return (cmd, ty, ⟨name, s, onnx⟩)

/-- The number of entries of some tensors. -/
def cards (ts : List TensorDecl) : Nat := (ts.map fun t => card t.shape).sum

/-- Read a query of version 2.0. -/
def readVersion2 (es : List Sexp) : Except String Query2 := do
  let mut nets : Array NetDecl := #[]
  let mut names : Names := {}
  let mut types : List String := []
  let mut n := 0
  let mut m := 0
  let mut fs : Array (Nat × Formula) := #[]
  for e in es do
    match e with
    | .list l (.sym _ "declare-network" :: .sym _ name :: items) =>
      unless fs.isEmpty do
        throw s!"property, line {l}: the networks are declared before the assertions"
      unless isName name do throw s!"property, line {l}: the name {name.take 40}"
      if nets.any (·.name == name) then throw s!"property, line {l}: {name} is declared twice"
      let mut same := none
      let mut ins : Array TensorDecl := #[]
      let mut hid : Array TensorDecl := #[]
      let mut outs : Array TensorDecl := #[]
      for i in items do
        match i with
        | .list k [.sym _ how, .sym _ other] =>
          unless how == "equal-to" || how == "isomorphic-to" do
            throw s!"property, line {k}: {how.take 40} is not known in a network declaration"
          if same.isSome || !(ins.isEmpty && hid.isEmpty && outs.isEmpty) then
            throw s!"property, line {k}: at most one {how}, before the inputs"
          let some d := nets.find? (·.name == other)
            | throw s!"property, line {k}: no network {other.take 40} before this one"
          if d.same.isSome then
            throw s!"property, line {k}: {other} is itself declared equal or isomorphic to another"
          same := some (how == "equal-to", other)
        | _ =>
          let (cmd, ty, t) ← readTensorDecl i
          unless ty == "real" || floatNames.contains ty do
            throw s!"property, line {i.line}: the element type {ty.take 40} is not supported \
              (real, or a floating-point type)"
          unless types.contains ty do types := ty :: types
          if names.contains t.name then
            throw s!"property, line {i.line}: {t.name} is declared twice"
          -- the final positions are given below; the name is reserved here
          names := names.insert t.name (false, 0, t.shape)
          match cmd with
          | "declare-input" =>
            unless hid.isEmpty && outs.isEmpty do
              throw s!"property, line {i.line}: the inputs come first"
            ins := ins.push t
          | "declare-hidden" =>
            unless outs.isEmpty do throw s!"property, line {i.line}: the outputs come last"
            hid := hid.push t
          | "declare-output" => outs := outs.push t
          | _ => throw s!"property, line {i.line}: {cmd.take 40} is not known in a network \
              declaration"
      if ins.isEmpty || outs.isEmpty then
        throw s!"property, line {l}: {name} needs an input and an output"
      let vals := hid ++ outs
      for t in ins do
        names := names.insert t.name (false, n, t.shape)
        n := n + card t.shape
      for t in vals do
        names := names.insert t.name (true, m, t.shape)
        m := m + card t.shape
      nets := nets.push ⟨name, same, some ins.toList, some vals.toList⟩
    | .list l [.sym _ "assert", a] =>
      fs := fs.push (l, ← readFormula names.var true (joinIndices a))
    | .list l (.sym _ cmd :: _) =>
      throw s!"property, line {l}: {cmd.take 40} is not taken in version 2.0 (declare-network and \
        assert with one formula are)"
    | _ => throw s!"property, line {e.line}: a command is expected"
  if nets.isEmpty then throw "property: no network is declared"
  if types.length > 1 then
    throw s!"property: the element types {types} together; one type everywhere is supported"
  return ⟨nets.toList, n, m, types == ["real"], fs.toList⟩

/-- **Read a VNN-LIB query**, of version 2.0 if it starts with `(vnnlib-version <2.0>)`, else of
version 1. Anything that is not taken is refused with its line. -/
def readQuery (text : String) : Except String Query2 := do
  match ← sexps text with
  | .list l (.sym _ "vnnlib-version" :: v) :: es =>
    match v with
    | [.sym _ "<2.0>"] => readVersion2 es
    | [.sym _ "<1.0>"] => throw s!"property, line {l}: a text of version 1 has no version command"
    | _ => throw s!"property, line {l}: only version <2.0> (and texts of version 1) are read"
  | _ =>
    let P ← parseVnnlib text
    unless 0 < P.n do throw "property: at least one input X_0"
    return ⟨[{ name := "" }], P.n, P.m, true, P.asserts⟩

end Englib.Cert
