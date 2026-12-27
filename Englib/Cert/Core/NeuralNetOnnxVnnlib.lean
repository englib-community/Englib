/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.NeuralNetGraphProof
public import Englib.Cert.Core.NeuralNetOnnxVnnlib.Query
public import Englib.Core.NeuralNet.GraphVnnlib.Defs
public import Englib.Core.NeuralNet.OnnxFile.Defs

/-!
# Certificates: VNN-LIB queries on ONNX files (JSON)

An `onnx-vnnlib-proof` certificate names the ONNX files of one or several networks and a VNN-LIB
file, with their SHA-256, and proves that the query is `unsat`: no input, with the values that the
networks give, meets all the assertions.

```json
{ "kind": "onnx-vnnlib-proof",
  "networks": [ { "onnx": { "file": "net.onnx", "sha256": "…" } } ],
  "property": { "file": "prop.vnnlib", "sha256": "…" },
  "proofs": [ [ {"ranges": true}, {"backward": [{}]} ], … ],
  "twins": [ [1, 21, 20] ] }
```

The checker reads both files itself: the networks with `Englib.Core.NeuralNet.OnnxFile`, the query
with `Cert.readQuery` (versions 1 and 2.0). `property` may also be the text. In version 2.0 each
network has the `name` of its declaration. The operations of the files become one network graph
(`Onnx.graphOf`): with several networks, their operations stand one after the other, each network
after the operation that takes its input from the vector of all inputs, and the last operations put
the values named by the property into one vector. The assertions are put in disjunctive normal form
(`Vnnlib.Formula.dnf`), and `proofs` gives, for each disjunct in order, a tree as in
`net-graph-proof` with `anyOf`: the claims are the atoms of the disjunct that are not bounds of one
input, negated, in order. An empty list is enough for a disjunct whose box is empty.

## Main definitions

* `Cert.OnnxVnnlibLit`, `Cert.VerifiedOnnxVnnlib`, `Cert.verifyOnnxVnnlib`.
* `Cert.readProblem`: the files as a problem of `Englib.Core.NeuralNet.GraphVnnlib`.

## Main statements

* `Cert.VerifiedOnnxVnnlib.unsat` (in `Englib.Cert.Core.NeuralNetOnnxVnnlib.Meaning`): **no real
  input meets all the assertions with the values that the networks give it**.

## Tags

certificate, JSON, ONNX, VNN-LIB, neural network, proof production
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

open Englib.NeuralNet Englib.NeuralNet.Vnnlib Englib.NeuralNet.GraphVnnlib
open Englib.NeuralNet.Onnx (Part Op card graphOf)

/-- The bytes of a file: a reference to it, or the list of its bytes. -/
structure Bytes where
  /-- The bytes. -/
  bytes : ByteArray

instance : FromJson Bytes := ⟨fun j => do
  let bad := "the bytes of a file are expected: {\"file\": …, \"sha256\": …}, or numbers up \
    to 255"
  match j with
  | .blob b =>
    let [n] := b.shape | throw bad
    let mut out := ByteArray.emptyWithCapacity n
    let step := b.strides.headD 0
    for i in [0:n] do
      let (v, d) := b.get (b.base + i * step)
      unless d = 1 ∧ 0 ≤ v ∧ v < 256 do throw bad
      out := out.push v.toNat.toUInt8
    return ⟨out⟩
  | j =>
    let mut out := ByteArray.empty
    for v in ← fromJson? (α := Array Nat) j do
      unless v < 256 do throw bad
      out := out.push v.toUInt8
    return ⟨out⟩⟩

instance : ToJson Bytes := ⟨fun b => toJson (b.bytes.toList.map (·.toNat))⟩

/-- A text, or the bytes of a file that holds it. -/
structure TextFile where
  /-- The text. -/
  text : String

instance : FromJson TextFile := ⟨fun j =>
  match j with
  | .str s => return ⟨s⟩
  | j => do
    let b ← fromJson? (α := Bytes) j
    match String.fromUTF8? b.bytes with
    | some s => return ⟨s⟩
    | none => throw "the file is not a text in UTF-8"⟩

instance : ToJson TextFile := ⟨fun t => .str t.text⟩

/-- A network of the certificate. -/
structure OnnxNetLit where
  /-- The name of its declaration in the property (version 2.0). -/
  name : Option String := none
  /-- The ONNX file. -/
  onnx : Bytes
  deriving FromJson, ToJson

/-- Raw (untrusted) `onnx-vnnlib-proof` certificate. -/
structure OnnxVnnlibLit where
  /-- Must be `"onnx-vnnlib-proof"`. -/
  kind : String
  /-- The networks. -/
  networks : Array OnnxNetLit
  /-- The VNN-LIB query. -/
  property : TextFile
  /-- A proof tree in preorder for each disjunct (empty for a disjunct whose box is empty). -/
  proofs : Array (Array GraphStepLit)
  /-- Nodes that are nearly the same, for networks that are: `[s, t, n]` says it of the nodes
  `s + i` and `t + i` for `i < n`. The checker then bounds their differences too. -/
  twins : Option (Array (Array Nat)) := none
  /-- A name for the network or the property (optional). -/
  name : Option String := none
  deriving FromJson, ToJson

/-- What the files say: the problem, and what a reader of the verdict should know. -/
structure FileProblem where
  /-- The networks side by side and the assertions. -/
  P : Problem
  /-- The line of each assertion. -/
  lines : List Nat
  /-- Whether the property speaks of real numbers; else of floating-point numbers, read here as real
  ones. -/
  real : Bool
  /-- Whether a batch normalisation has a rounded factor (`OnnxFile.invSqrt`). -/
  approx : Bool

/-- The network of a declaration, and its part of the problem; `off` inputs stand before its own. -/
def readPart (d : NetDecl) (file : ByteArray) (off : Nat) :
    Except String (OnnxFile.Net × Part) := do
  let what := if d.name.isEmpty then "networks[0]" else s!"network {d.name}"
  let net ← (OnnxFile.read file (d.inputs.map (·.map (·.shape)))).mapError
    fun e => s!"{what}: {e}"
  let outs ← match d.values with
    | none =>                           -- version 1: one input `X` and one output `Y`
      match net.inputs, net.outputs with
      | [_], [(i, s)] => pure [(i, card s)]
      | _, _ => throw s!"{what}: a property of version 1 speaks of one input and one output; the \
          file has {net.inputs.length} and {net.outputs.length}"
    | some vals => do
      let given := vals.filter (·.onnx.isNone)
      unless given.length = net.outputs.length do
        throw s!"{what}: {net.outputs.length} outputs, the property declares {given.length}"
      let hidden ← (vals.filterMap fun t => t.onnx.map (t, ·)).mapM fun (t, name) =>
        match net.env[name]? with
        | some (.node i s) => return (t, i, s)
        | _ => throw s!"{what}: no computed tensor {name} for {t.name}"
      let outs := given.zip net.outputs
      (hidden ++ outs).mapM fun (t, i, s) => do
        unless t.shape = s do
          throw s!"{what}: {t.name} has the shape {t.shape} in the property and {s} in the file"
        return (i, card s)
  let n := (net.inputs.map card).sum
  return (net, ⟨(Array.range n).map (off + ·), net.ops, outs⟩)

/-- **The problem that the files state.** `files`: the ONNX files, with the names of their networks
in the property. -/
def readProblem (files : List (Option String × ByteArray)) (text : String) :
    Except String FileProblem := do
  let q ← readQuery text
  unless files.length = q.nets.length do
    throw s!"networks: {q.nets.length} are declared in the property, {files.length} given"
  let mut parts : Array Part := #[]
  let mut nets : Array (String × ByteArray × OnnxFile.Net) := #[]
  let mut off := 0
  for d in q.nets do
    let file ← match files with
      | [(none, f)] => pure f
      | [(some a, f)] =>
        if d.name.isEmpty || a == d.name then pure f
        else throw s!"networks: no file for the network {d.name}"
      | _ => match files.filter (·.1 == some d.name) with
        | [(_, f)] => pure f
        | _ => throw s!"networks: one file named {d.name} is expected"
    let (net, part) ← readPart d file off
    if let some (equal, other) := d.same then
      let some (_, f, o) := nets.find? (·.1 == other) | throw "networks"
      if equal then
        unless f == file do throw s!"network {d.name}: not the same file as {other} (equal-to)"
      else unless net.isomorphic o do
        throw s!"network {d.name}: other operations or shapes than {other} (isomorphic-to)"
    if let some (_, _, o) := nets[0]? then
      unless o.opset = net.opset do
        throw s!"network {d.name}: operator sets {o.opset} and {net.opset} in one property"
    nets := nets.push (d.name, file, net)
    parts := parts.push part
    off := off + part.ins.size
  let P : Problem := ⟨off, parts.toList, q.asserts.map (·.2)⟩
  unless off = q.n do throw s!"property: {q.n} inputs are declared and the network has {off}"
  unless P.m = q.m do throw s!"property: {q.m} outputs are declared and the network has {P.m}"
  return ⟨P, q.asserts.map (·.1), q.real, nets.any (·.2.2.approx)⟩

/-- A verified `onnx-vnnlib-proof` certificate. -/
structure VerifiedOnnxVnnlib where
  /-- The bytes of the ONNX files, with the names of their networks in the property. -/
  files : List (Option String × ByteArray)
  /-- The text of the property. -/
  text : String
  /-- What they say. -/
  F : FileProblem
  /-- **The problem is what the reader makes of the files.** -/
  read : readProblem files text = .ok F
  /-- The proof of each disjunct. -/
  proofs : List (Option GraphProof.Tree)
  /-- The pairs of nodes that are nearly the same. -/
  twins : List (Nat × Nat)
  /-- **Proof**: the check passes. -/
  ok : unsatB F.P proofs twins = true

/-- The number of entries of each node of a graph with an input of `n` entries. -/
def opSizes (n : Nat) (ops : List Op) : Array Nat :=
  ops.foldl (fun sz op => sz.push <| match op with
    | .gemm _ p => p.m * p.n
    | .lin _ p => card p.out
    | .conv _ p => p.O * (p.oH * p.oW)
    | .pick _ ix _ => ix.size
    | .pool _ c p => c * (p.oH * p.oW)
    | .relu s | .leaky s _ | .add s _ | .sigmoid s | .tanh s | .softmax s => sz.getD s 0) #[n]

/-- The pairs of `twins`, for a graph of `nodes` nodes. -/
def twinPairs (nodes : Nat) (tw : Array (Array Nat)) : Except String (List (Nat × Nat)) := do
  let mut out : Array (Nat × Nat) := #[]
  for r in tw, i in [0:tw.size] do
    unless r.size = 3 do throw s!"twins[{i}]: give [first node, first twin, how many]"
    unless r[0]! < r[1]! ∧ r[1]! + r[2]! ≤ nodes do
      throw s!"twins[{i}]: the {r[2]!} nodes from {r[1]!} must exist, after those from {r[0]!}"
    out := out ++ (Array.range r[2]!).map fun k => (r[0]! + k, r[1]! + k)
  return out.toList

/-- Why a disjunct fails (for messages). -/
def onnxCaseError (P : Problem) (i : Nat) (c : List Atom) (t : Option GraphProof.Tree) :
    String :=
  match mkCase P.graph P.n P.m c with
  | none => s!"property, disjunct {i}: no box"
  | some Q => match t with
    | none => s!"proofs[{i}]: no steps, but the box of disjunct {i} is not empty"
    | some t => match graphProofWhy GraphProof.exactA Q t with
      | .error e =>
        if e.startsWith notProvedPrefix then
          notProved s!"disjunct {i}, {e.dropPrefix notProvedPrefix}"
        else s!"disjunct {i}: {e}"
      | .ok _ => s!"disjunct {i}: the check failed"

/-- The first input without a bound in a disjunct, for a message. -/
def noBound (n : Nat) (c : List Atom) : Option String :=
  let B := bounds n c
  let free (side : Array (Option Rat)) := (List.range n).find? fun j => (side.getD j none).isNone
  match free B.1, free B.2 with
  | some j, _ => some s!"input entry {j} has no lower bound (a box on the inputs is required)"
  | _, some j => some s!"input entry {j} has no upper bound (a box on the inputs is required)"
  | _, _ => none

/-- Validate a raw `onnx-vnnlib-proof` certificate. -/
def verifyOnnxVnnlib (cert : OnnxVnnlibLit) : Except String VerifiedOnnxVnnlib := do
  unless cert.kind = "onnx-vnnlib-proof" do
    throw s!"kind: expected \"onnx-vnnlib-proof\", got \"{cert.kind}\""
  let files := cert.networks.toList.map fun f => (f.name, f.onnx.bytes)
  match hF : readProblem files cert.property.text with
  | .error e => throw e
  | .ok F =>
    for f in F.P.asserts, l in F.lines do
      if f.count ≤ vnnlibMaxDisjuncts && f.dnf.isNone then
        throw s!"property, line {l}: a term is not linear (a product of variables, or a division \
          by a variable or by 0)"
    let P := F.P.reduce
    let count := (conj P.asserts).count
    unless count ≤ vnnlibMaxDisjuncts do
      throw s!"property: up to {count} disjuncts in the normal form, more than {vnnlibMaxDisjuncts}"
    let some D := (conj P.asserts).dnf | throw "property: a term is not linear"
    unless D.length = cert.proofs.size do
      throw s!"proofs: one per disjunct of the property ({D.length}), got {cert.proofs.size}"
    let sizes := opSizes P.n (graphOf P.n P.parts)
    let mut ts : Array (Option GraphProof.Tree) := #[]
    for steps in cert.proofs, c in D, i in [0:cert.proofs.size] do
      if let some e := noBound P.n c then throw s!"property, disjunct {i}: {e}"
      if steps.isEmpty then ts := ts.push none
      else
        let na := ((claimsOf P.n P.m c).getD []).length
        match graphTree steps sizes 1 na (steps.size + 1) 0 with
        | .error e => throw s!"proofs[{i}], {e}"
        | .ok (t, k) =>
          unless k = steps.size do
            throw s!"proofs[{i}]: {steps.size - k} steps after the end of the tree"
          ts := ts.push (some t)
    let tl := ts.toList
    let tw ← twinPairs sizes.size (cert.twins.getD #[])
    if h : unsatCore P tl tw = true then
      return ⟨files, cert.property.text, F, hF, tl, tw, h⟩
    else
      for c in D, t in tl, i in [0:D.length] do
        unless caseOk P.graph P.n P.m c t tw do throw (onnxCaseError P i c t)
      throw "the check failed"

/-- `verifyOnnxVnnlib` of a certificate's JSON value. -/
def verifyOnnxVnnlibOfJson (j : Json) : Except String VerifiedOnnxVnnlib := do
  let cert ← fromJson? (α := OnnxVnnlibLit) j
  verifyOnnxVnnlib cert

/-- Parse a JSON string and `verifyOnnxVnnlib` it. -/
def verifyOnnxVnnlibJson (s : String) : Except String VerifiedOnnxVnnlib := do
  let j ← Json.parse s
  verifyOnnxVnnlibOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CoreNeuralNetOnnxVnnlib

open Englib.Run Englib.Cert

/-- Checks `onnx-vnnlib-proof` certificates. A property on floating-point tensors has the verdict
`unsat-over-reals`. -/
def checkOnnxVnnlib : KindCheck := .json fun j => do
  let V ← verifyOnnxVnnlibOfJson j
  let P := V.F.P
  let ops := (P.parts.map (·.ops.size)).sum
  let leaves := (V.proofs.filterMap fun t => t.map graphLeaves).sum
  let nets := if P.parts.length = 1 then "" else s!"{P.parts.length} networks, "
  pure (if V.F.real then "unsat" else "unsat-over-reals",
    s!"  (no input meets all the {P.asserts.length} assertions; {nets}{P.n} inputs, {P.m} outputs, \
      {ops} operations, {V.proofs.length} disjuncts, {leaves} leaves; ",
    (if V.F.real then [] else ["the property speaks of floating-point numbers, and this verdict of \
        the networks over the real numbers: a runtime rounds"]) ++
    (if V.F.approx then ["the factors 1 / √(var + epsilon) of a batch normalisation are taken \
        within 2^(−64)"] else []) ++
    ["the assertions describe the counterexamples, as in the competition's benchmarks: a file \
       that asserts the outputs that are wanted gets the opposite answer",
      "the networks mean their values over the real numbers: rounding in floating point is not \
        included",
      "the files are those of the deployed networks"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "onnx-vnnlib-proof", check := checkOnnxVnnlib,
    help := "  kind = onnx-vnnlib-proof: no input of the networks in ONNX files meets a\n" ++
      "    VNN-LIB query (versions 1 and 2.0); both files are read by the checker\n" }]

end Englib.Cert.Kinds.CoreNeuralNetOnnxVnnlib
