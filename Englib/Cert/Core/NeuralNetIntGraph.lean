/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public meta import Englib.Run.Deriving
public import Englib.Core.NeuralNet.IntGraph.Defs

/-!
# Properties of integer networks with convolutions (JSON)

A `quantized-graph-proof` certificate claims linear properties of the outputs of a network that runs
in integers (convolutions, depthwise convolutions, dense layers, residual additions, pooling, fused
ReLU and ReLU6), for every integer input of a box, with the requantisation rule of a named runtime
(`Englib.Core.NeuralNet.IntGraph`, `Englib.Core.NeuralNet.Requant`):

```json
{ "kind": "quantized-graph-proof",
  "nodes": [ { "op": "conv2d", "channels": 1, "height": 8, "width": 8, "kernel": [...],
               "bias": [...], "inputZero": -128 },
             { "op": "requantize", "law": "litert-single-rounding-2.18",
               "multiplier": [1518500250, ...], "shift": [-7, ...], "outputZero": -128 },
             { "op": "clamp", "min": -128, "max": 127 }, ... ],
  "inputLow": [...], "inputHigh": [...],
  "claims": [ { "objective": [-1, 1, 0], "bound": -1 } ],
  "samples": [ { "input": [...], "output": [...] } ],
  "proof": [ {"ranges": true},
             {"split": [2, 40], "value": -128},
             {"backward": [{}]},
             {"backward": [{"slopes": [{"op": 2, "entries": [3], "values": ["1/4"]}]}]} ] }
```

Every number of the network, of the box and of the claims is an integer, except the factors of the
laws that take a real one. Node 0 is the input and node `k + 1` the output of `nodes[k]`. A claim is
`objective · y ≤ bound`, or `anyOf`: at least one of several. `proof` lists a tree in preorder:
`{"ranges": true}`, followed by its subtree, narrows the boxes of the nodes; `{"split": [i, j],
"value": v}` is followed by the case `≤ v` of entry `j` of node `i`, then the case `≥ v + 1`;
`{"backward": [...]}` is a leaf, with an entry per claim. `samples` are inputs with the outputs that
the runtime gave: the checker runs the network on them and compares.

## Main definitions

* `Cert.VerifiedIntGraph`, `Cert.verifyIntGraphJson`.

## Main statements

* `Cert.VerifiedIntGraph.holds`, `fits`, `samples_eq` (in
  `Englib.Cert.Core.NeuralNetIntGraph.Meaning`): **every integer input of the box gives an output
  that meets every claim**, no accumulator overflows, and the samples agree.

## Tags

certificate, JSON, neural network, quantisation, int8, convolution, LiteRT, CMSIS-NN, ONNX
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

open Englib.NeuralNet
open Englib.NeuralNet.IntGraph (IOp Ineq Leaf Query Tree Window)
open Englib.NeuralNet.Requant (Law)

/-- One operation of an integer network in JSON; which fields it needs depends on `op`
(`intOpFields`). -/
structure IntOpLit where
  /-- `"conv2d"`, `"dense"`, `"scale"`, `"add"`, `"sumpool2d"`, `"maxpool2d"`, `"select"`,
  `"requantize"` or `"clamp"`. -/
  op : String
  /-- The node it reads (default: the node just before it). -/
  input : Option Nat := none
  /-- The two nodes of an `add`. -/
  inputs : Option (Array Nat) := none
  /-- `dense`: weights, one row per output. -/
  weights : Option (Array (Array Int)) := none
  /-- `conv2d`: the kernel, `[out][in of the group][row][column]`. -/
  kernel : Option (Array (Array (Array (Array Int)))) := none
  /-- `dense`, `conv2d`: biases (one per output, one per output channel). -/
  bias : Option (Array Int) := none
  /-- The zero point taken off the input of a `conv2d`, `dense`, `scale` or `sumpool2d`
  (default 0). -/
  inputZero : Option Int := none
  /-- `scale`: the factor of `x − inputZero`. -/
  factor : Option Int := none
  /-- The bits of the accumulator (default 32; 0: not an accumulator, no range to check). -/
  accumulatorBits : Option Nat := none
  /-- `conv2d`, `sumpool2d`, `maxpool2d`: the channels of the input. -/
  channels : Option Nat := none
  /-- The rows of the input image. -/
  height : Option Nat := none
  /-- The columns of the input image. -/
  width : Option Nat := none
  /-- `conv2d`: the groups of channels (default 1; as many as the channels: depthwise). -/
  groups : Option Nat := none
  /-- `sumpool2d`, `maxpool2d`: the window, `[rows, columns]`. -/
  size : Option (Array Nat) := none
  /-- The steps, `[rows, columns]` (default 1, 1). -/
  stride : Option (Array Nat) := none
  /-- The padding, `[top, left, bottom, right]` (default 0). -/
  padding : Option (Array Nat) := none
  /-- `select`: the entry of the input that each output copies. -/
  indices : Option (Array Nat) := none
  /-- `requantize`: the name of the law. -/
  law : Option String := none
  /-- `requantize`: a factor, or an integer multiplier `M` of `M / 2^31`, per channel. -/
  multiplier : Option (Array RatLit) := none
  /-- `requantize`: the shifts of the fixed-point laws, per channel. -/
  shift : Option (Array Int) := none
  /-- `requantize`: the numbers of entries of an average, per channel or per output. -/
  divisor : Option (Array Nat) := none
  /-- `requantize`: the zero point of the output (default 0). -/
  outputZero : Option Int := none
  /-- `clamp`: the least output. -/
  min : Option Int := none
  /-- `clamp`: the greatest output. -/
  max : Option Int := none
  deriving FromJson, ToJson

/-- A linear inequality `objective · y ≤ bound` on the outputs. -/
structure IntIneqLit where
  /-- The weights of the outputs. -/
  objective : Array Int
  /-- The bound. -/
  bound : Int
  deriving FromJson, ToJson

/-- A claim: an inequality (`objective`, `bound`), or `anyOf`. -/
structure IntClaimLit where
  /-- The weights of the outputs. -/
  objective : Option (Array Int) := none
  /-- The bound. -/
  bound : Option Int := none
  /-- Inequalities of which every input must meet at least one. -/
  anyOf : Option (Array IntIneqLit) := none
  deriving FromJson, ToJson

/-- Numbers for some entries of an operation's input or of a node. -/
structure IntHintLit where
  /-- For `slopes`: the operation, its index in `nodes`. -/
  op : Option Nat := none
  /-- For `parts`: the node. -/
  node : Option Nat := none
  /-- The entries. -/
  entries : Array Nat
  /-- Their numbers. -/
  values : Array RatLit
  deriving FromJson, ToJson

/-- A backward bound for one claim. -/
structure IntBackLit where
  /-- The slopes that differ from the checker's own. -/
  slopes : Option (Array IntHintLit) := none
  /-- Parts of the coefficients of a node to bound by its box. -/
  parts : Option (Array IntHintLit) := none
  /-- The weights of the inequalities of an `anyOf` (default: 1 each). -/
  weights : Option (Array Nat) := none
  deriving FromJson, ToJson

/-- A node of the proof tree. -/
structure IntStepLit where
  /-- A case split on `[node, entry]`: `≤ value`, then `≥ value + 1`. -/
  split : Option (Array Nat) := none
  /-- Where the split cuts. -/
  value : Option Int := none
  /-- `true`: the boxes of the nodes are narrowed by backward bounds; the subtree follows. -/
  ranges : Option Bool := none
  /-- A leaf: a backward bound per claim. -/
  backward : Option (Array IntBackLit) := none
  deriving FromJson, ToJson

/-- An input with the output that the runtime gave. -/
structure IntSampleLit where
  /-- The input. -/
  input : Array Int
  /-- The output. -/
  output : Array Int
  deriving FromJson, ToJson

/-- Raw (untrusted) `quantized-graph-proof` certificate. -/
structure IntGraphLit where
  /-- Must be `"quantized-graph-proof"`. -/
  kind : String
  /-- The operations, in order. -/
  nodes : Array IntOpLit
  /-- Lower ends of the input box. -/
  inputLow : Array Int
  /-- Upper ends of the input box. -/
  inputHigh : Array Int
  /-- The claims, all to be proved. -/
  claims : Array IntClaimLit
  /-- Inputs with the outputs that the runtime gave (optional). -/
  samples : Option (Array IntSampleLit) := none
  /-- The proof tree, in preorder. -/
  proof : Array IntStepLit
  /-- A name for the network or the property (optional). -/
  name : Option String := none
  deriving FromJson, ToJson

/-- Whether the network gives the recorded output on every sample. -/
def samplesOk (ops : Array IOp) (ss : List (Array Int × Array Int)) : Bool :=
  ss.all fun s => IntGraph.out ops s.1 == s.2

/-- A verified `quantized-graph-proof` certificate. -/
structure VerifiedIntGraph where
  /-- The query. -/
  Q : Query
  /-- The proof tree. -/
  t : Tree
  /-- The samples: inputs and recorded outputs. -/
  samples : List (Array Int × Array Int)
  /-- **Proof**: the check passes. -/
  ok : IntGraph.check Q t = true
  /-- **Proof**: the network gives the recorded outputs. -/
  okSamples : samplesOk Q.ops samples = true

/-! ### Reading the operations -/

/-- The fields that an operation may have besides `op`: another one is refused, as it would be
ignored. -/
def intOpFields : String → Option (List String)
  | "conv2d" => some ["input", "kernel", "bias", "inputZero", "accumulatorBits", "channels",
      "height", "width", "groups", "stride", "padding"]
  | "dense" => some ["input", "weights", "bias", "inputZero", "accumulatorBits"]
  | "scale" => some ["input", "factor", "inputZero", "accumulatorBits"]
  | "add" => some ["inputs", "accumulatorBits"]
  | "sumpool2d" => some ["input", "inputZero", "accumulatorBits", "channels", "height", "width",
      "size", "stride", "padding"]
  | "maxpool2d" => some ["input", "channels", "height", "width", "size", "stride", "padding"]
  | "select" => some ["input", "indices"]
  | "requantize" => some ["input", "law", "multiplier", "shift", "divisor", "outputZero"]
  | "clamp" => some ["input", "min", "max"]
  | _ => none

/-- Refuse a field that its operation does not use. -/
def checkIntOpFields (nodes : Array Json) : Except String Unit := do
  for j in nodes, k in [0:nodes.size] do
    let some kv := j.getObj?.toOption | throw s!"nodes[{k}]: an operation expected"
    let some op := (j.getObjVal? "op").toOption.bind (·.getStr?.toOption)
      | throw s!"nodes[{k}].op: the name of an operation expected"
    let some fs := intOpFields op | throw s!"nodes[{k}].op: unknown operation \"{op}\""
    for (f, _) in kv do
      unless f = "op" ∨ fs.contains f do
        throw s!"nodes[{k}]: the operation \"{op}\" has no field \"{f}\""

/-- A required field. -/
def intNeed {α : Type} (name : String) : Option α → Except String α
  | some a => pure a
  | none => throw s!"{name}: required for this operation"

/-- The length of an array, checked. -/
def intSize {α : Type} (name : String) (a : Array α) (n : Nat) : Except String Unit := do
  unless a.size = n do throw s!"{name}: expected {n} entries, got {a.size}"

/-- The window of an operation on an image, checked against the size `n` of its input. -/
def intWindow (name : String) (o : IntOpLit) (n kh kw : Nat) : Except String Window := do
  let C ← intNeed s!"{name}.channels" o.channels
  let H ← intNeed s!"{name}.height" o.height
  let W ← intNeed s!"{name}.width" o.width
  unless C * H * W = n do
    throw s!"{name}: channels × height × width = {C * H * W}, but the input has {n} entries"
  unless 0 < C ∧ 0 < H ∧ 0 < W do throw s!"{name}: channels, height and width at least 1"
  let st := o.stride.getD #[1, 1]
  intSize s!"{name}.stride" st 2
  let pd := o.padding.getD #[0, 0, 0, 0]
  intSize s!"{name}.padding" pd 4
  let w : Window := ⟨C, H, W, kh, kw, st[0]!, st[1]!, pd[0]!, pd[1]!, pd[2]!, pd[3]!⟩
  unless 0 < w.sh ∧ 0 < w.sw do throw s!"{name}.stride: at least 1"
  unless 0 < kh ∧ 0 < kw do throw s!"{name}: an empty window"
  unless kh ≤ H + w.pt + w.pb ∧ kw ≤ W + w.pl + w.pr do
    throw s!"{name}: the window is larger than the padded image"
  unless w.pt < kh ∧ w.pb < kh ∧ w.pl < kw ∧ w.pr < kw do
    throw s!"{name}.padding: less than the window"
  pure w

/-- One output per channel and position of a window: `f c r s`, channel after channel, row after
row. -/
def perOutput {α : Type} (w : Window) (channels : Nat) (f : Nat → Nat → Nat → α) : Array α :=
  let oh := w.outH
  let ow := w.outW
  (Array.range (channels * oh * ow)).map fun i => f (i / (oh * ow)) (i / ow % oh) (i % ow)

/-- The laws of a requantisation, one per entry of an input of `n` entries: the parameters are
given for equal blocks of entries (one: for all; one per channel; one per entry). -/
def intLaws (name : String) (o : IntOpLit) (n : Nat) : Except String (Array Law) := do
  let law ← intNeed s!"{name}.law" o.law
  let per (what : String) (Ls : Array Law) : Except String (Array Law) := do
    unless 0 < Ls.size ∧ n % Ls.size = 0 do
      throw s!"{name}.{what}: {Ls.size} numbers for {n} entries: give one, one per channel \
        or one per entry"
    let b := n / Ls.size
    pure ((Array.range n).map fun j => Ls.getD (j / b) default)
  let none' {α : Type} (what : String) (a : Option α) : Except String Unit := do
    if a.isSome then throw s!"{name}.{what}: the law \"{law}\" has none"
  if let some mk := Law.ofFactor law then
    none' "shift" o.shift
    none' "divisor" o.divisor
    let m ← intNeed s!"{name}.multiplier" o.multiplier
    checkVector s!"{name}.multiplier" m m.size
    per "multiplier" (m.map fun q => mk q.toRat)
  else if let some mk := Law.ofFixed law then
    none' "divisor" o.divisor
    let m ← intNeed s!"{name}.multiplier" o.multiplier
    let s ← intNeed s!"{name}.shift" o.shift
    checkVector s!"{name}.multiplier" m m.size
    intSize s!"{name}.shift" s m.size
    let M := m.map RatLit.toRat
    unless M.all (·.den == 1) do throw s!"{name}.multiplier: integers for the law \"{law}\""
    per "multiplier" (Array.zipWith (fun q s => mk q.num s) M s)
  else if law = Law.name (.litertAverage2_18 1) then
    none' "multiplier" o.multiplier
    none' "shift" o.shift
    let d ← intNeed s!"{name}.divisor" o.divisor
    per "divisor" (d.map .litertAverage2_18)
  else throw s!"{name}.law: unknown law \"{law}\""

/-- The bits of an accumulator by default. -/
def intAccBits : Nat := 32

/-- Read one operation, given the sizes of the nodes before it: the operation and the size of its
output. -/
def readIntOp (k : Nat) (o : IntOpLit) (sizes : Array Nat) : Except String (IOp × Nat) := do
  let name := s!"nodes[{k}]"
  let src := o.input.getD k
  unless src < sizes.size do throw s!"{name}.input: node {src} is not before it"
  let n := sizes.getD src 0
  let z := o.inputZero.getD 0
  let bits := o.accumulatorBits.getD intAccBits
  match o.op with
  | "conv2d" =>
    let K ← intNeed s!"{name}.kernel" o.kernel
    let b ← intNeed s!"{name}.bias" o.bias
    let g := o.groups.getD 1
    unless 0 < K.size do throw s!"{name}.kernel: at least one output channel"
    let k0 := (K.getD 0 #[]).getD 0 #[]
    let kh := k0.size
    let kw := (k0.getD 0 #[]).size
    let w ← intWindow name o n kh kw
    unless 0 < g ∧ w.C % g = 0 ∧ K.size % g = 0 do
      throw s!"{name}.groups: {g} does not divide the {w.C} input and {K.size} output channels"
    let m := w.C / g
    for ko in K, a in [0:K.size] do
      intSize s!"{name}.kernel[{a}]" ko m
      for kc in ko, c in [0:m] do
        intSize s!"{name}.kernel[{a}][{c}]" kc kh
        for ki in kc, i in [0:kh] do intSize s!"{name}.kernel[{a}][{c}][{i}]" ki kw
    intSize s!"{name}.bias" b K.size
    let rows := perOutput w K.size fun c r s =>
      let ko := K.getD c #[]
      (w.convRow (fun c a b => ((ko.getD c #[]).getD a #[]).getD b 0) (c / (K.size / g) * m) m r
        s).toArray
    let bias := perOutput w K.size fun c _ _ => b.getD c 0
    pure (.lin src z rows bias bits, rows.size)
  | "dense" =>
    let W ← intNeed s!"{name}.weights" o.weights
    let b ← intNeed s!"{name}.bias" o.bias
    unless 0 < W.size do throw s!"{name}.weights: at least one row"
    for row in W, r in [0:W.size] do intSize s!"{name}.weights[{r}]" row n
    intSize s!"{name}.bias" b W.size
    let rows := W.map fun row => ((Array.range row.size).zip row).filter (·.2 != 0)
    pure (.lin src z rows b bits, W.size)
  | "scale" =>
    let f ← intNeed s!"{name}.factor" o.factor
    pure (.lin src z ((Array.range n).map fun j => #[(j, f)]) (Array.replicate n 0) bits, n)
  | "add" =>
    let some #[a, b] := o.inputs | throw s!"{name}.inputs: two nodes expected"
    unless a < sizes.size ∧ b < sizes.size do
      throw s!"{name}.inputs: nodes before this one expected"
    unless sizes.getD a 0 = sizes.getD b 0 do
      throw s!"{name}.inputs: the nodes have {sizes.getD a 0} and {sizes.getD b 0} entries"
    pure (.add a b bits, sizes.getD a 0)
  | "sumpool2d" | "maxpool2d" =>
    let sz ← intNeed s!"{name}.size" o.size
    intSize s!"{name}.size" sz 2
    let w ← intWindow name o n sz[0]! sz[1]!
    let gs := perOutput w w.C fun c r s => (w.cover c r s).toArray
    if o.op = "maxpool2d" then pure (.pool src gs, gs.size)
    else pure (.lin src z (gs.map (·.map (·, 1))) (Array.replicate gs.size 0) bits, gs.size)
  | "select" =>
    let ix ← intNeed s!"{name}.indices" o.indices
    unless 0 < ix.size do throw s!"{name}.indices: at least one"
    unless ix.all (· < n) do throw s!"{name}.indices: the input has {n} entries"
    pure (.pool src (ix.map fun i => #[i]), ix.size)
  | "requantize" =>
    let Ls ← intLaws name o n
    unless Ls.all (·.valid) do
      throw s!"{name}: the parameters of the law are out of its range (a multiplier from 0 to \
        2^31 − 1 with a shift from −31 to 30, a factor at least 0, a divisor at least 1)"
    pure (.requant src Ls (o.outputZero.getD 0), n)
  | "clamp" =>
    let lo ← intNeed s!"{name}.min" o.min
    let hi ← intNeed s!"{name}.max" o.max
    unless lo ≤ hi do throw s!"{name}.max: below min"
    pure (.clamp src lo hi, n)
  | s => throw s!"{name}.op: unknown operation \"{s}\""

/-! ### Reading the claims and the proof -/

/-- A claim as a clause: a list of inequalities of which one must hold. -/
def readIntClaim (name : String) (width : Nat) (c : IntClaimLit) :
    Except String (List Ineq) := do
  match c.objective, c.bound, c.anyOf with
  | some a, some d, none =>
    intSize s!"{name}.objective" a width
    pure [(a.toList, d)]
  | none, none, some cl =>
    unless 0 < cl.size do throw s!"{name}.anyOf: at least one inequality (none could hold)"
    for q in cl, i in [0:cl.size] do intSize s!"{name}.anyOf[{i}].objective" q.objective width
    pure (cl.toList.map fun q => (q.objective.toList, q.bound))
  | _, _, _ => throw s!"{name}: give objective and bound, or anyOf"

/-- Numbers for entries, in units of `2^(−fracBits)` (rounded down: any numbers give true
bounds), stored under their operation or node. -/
def readIntHints (what : String) (n : Nat) (key : IntHintLit → Option Nat)
    (hs : Array IntHintLit) : Except String (Array (List (Nat × Int))) := do
  let mut out : Array (List (Nat × Int)) := if hs.isEmpty then #[] else Array.replicate n []
  for h in hs, i in [0:hs.size] do
    let some k := key h | throw s!"{what}[{i}]: say which operation (slopes) or node (parts)"
    unless k < n do throw s!"{what}[{i}]: no operation or node {k}"
    checkVector s!"{what}[{i}].values" h.values h.entries.size
    out := out.setIfInBounds k
      (h.entries.toList.zip (h.values.toList.map fun q => (q.toRat * (IntGraph.unit : Rat)).floor))
  pure out

/-- A backward bound, for `nOps` operations. -/
def readIntLeaf (what : String) (nOps : Nat) (cl : List Ineq) (b : IntBackLit) :
    Except String Leaf := do
  let slopes ← readIntHints s!"{what}.slopes" nOps (·.op) (b.slopes.getD #[])
  let parts ← readIntHints s!"{what}.parts" (nOps + 1) (·.node) (b.parts.getD #[])
  if let some w := b.weights then intSize s!"{what}.weights" w cl.length
  pure { slopes, parts, weights := (b.weights.getD #[]).toList.map Int.ofNat }

/-- The tree from its preorder list, from step `i`: the tree and the next step (`sizes` those of the
nodes). -/
def readIntTree (steps : Array IntStepLit) (sizes : Array Nat) (cls : List (List Ineq)) :
    Nat → Nat → Except String (Tree × Nat)
  | 0, _ => throw "proof: the tree is too deep (a split without its two cases?)"
  | fuel + 1, i => do
    let some st := steps[i]? | throw s!"proof: step {i} is missing (a split needs two cases)"
    match st.split, st.ranges, st.backward with
    | some s, none, none =>
      let some v := st.value | throw s!"proof[{i}].value: required for a split"
      unless s.size = 2 do throw s!"proof[{i}].split: give [node, entry]"
      unless s[0]! < sizes.size ∧ s[1]! < sizes.getD s[0]! 0 do
        throw s!"proof[{i}].split: no entry {s[1]!} in node {s[0]!}"
      let (t0, k0) ← readIntTree steps sizes cls fuel (i + 1)
      let (t1, k1) ← readIntTree steps sizes cls fuel k0
      return (.split s[0]! s[1]! v t0 t1, k1)
    | none, some true, none =>
      let (t, k) ← readIntTree steps sizes cls fuel (i + 1)
      return (.ranges t, k)
    | none, none, some bs =>
      intSize s!"proof[{i}].backward" bs cls.length
      let ls ← (bs.toList.zip cls).mapIdxM fun r p =>
        readIntLeaf s!"proof[{i}].backward[{r}]" (sizes.size - 1) p.2 p.1
      return (.leaf ls, i + 1)
    | _, _, _ => throw s!"proof[{i}]: give one of split, ranges (true) or backward"

/-- The query, the tree and the samples of a certificate, checked for sense. -/
def readIntGraph (c : IntGraphLit) :
    Except String (Query × Tree × List (Array Int × Array Int)) := do
  let n := c.inputLow.size
  unless 0 < n do throw "inputLow: at least one input"
  unless 0 < c.nodes.size do throw "nodes: at least one operation"
  intSize "inputHigh" c.inputHigh n
  for a in c.inputLow, b in c.inputHigh, j in [0:n] do
    unless a ≤ b do throw s!"inputHigh[{j}]: {b} is below inputLow[{j}]"
  let mut sizes : Array Nat := #[n]
  let mut ops : Array IOp := #[]
  for o in c.nodes, k in [0:c.nodes.size] do
    let (op, m) ← readIntOp k o sizes
    ops := ops.push op
    sizes := sizes.push m
  let width := sizes.back!
  unless 0 < c.claims.size do throw "claims: at least one"
  let cls ← c.claims.toList.mapIdxM fun i cl => readIntClaim s!"claims[{i}]" width cl
  let ss := c.samples.getD #[]
  for s in ss, i in [0:ss.size] do
    intSize s!"samples[{i}].input" s.input n
    intSize s!"samples[{i}].output" s.output width
  let (t, k) ← readIntTree c.proof sizes cls (c.proof.size + 1) 0
  unless k = c.proof.size do throw s!"proof: {c.proof.size - k} steps after the end of the tree"
  return (⟨ops, c.inputLow, c.inputHigh, cls⟩, t, ss.toList.map fun s => (s.input, s.output))

/-! ### Why a proof fails -/

/-- Why an operation fails its conditions on the boxes. -/
def intStepWhy (k : Nat) (bs : IntGraph.Boxes) : IOp → String
  | .lin s z rows b bits =>
    let lu := IntGraph.boxOf bs s
    let r := Array.zipWith (fun row bi =>
      (bi.natAbs : Int) + (IntGraph.rowBounds z lu.1 lu.2 row).2.2) rows b
    let m := r.foldl max 0
    s!"nodes[{k}]: the accumulator may overflow its {bits} bits: the magnitudes of its terms may \
      sum to {m}, above {IntGraph.cap bits}"
  | .add _ _ bits => s!"nodes[{k}]: the sum may overflow its {bits} bits"
  | .requant _ _ _ =>
    s!"nodes[{k}]: a step of the law, or its result, may leave the 32-bit integers"
  | .pool _ _ => s!"nodes[{k}]: an empty window"
  | .clamp _ _ _ => s!"nodes[{k}]: max below min"

/-- The first clause that a leaf does not prove, with the best bound, on given boxes. -/
def intLeafWhy (ops : Array IOp) (bs : IntGraph.Boxes) (path : List String) :
    Nat → List (List Ineq) → List Leaf → Option String
  | _, [], _ => none
  | k, cl :: cls, ls =>
    let L := ls.headD {}
    if IntGraph.clauseOk ops bs L cl then intLeafWhy ops bs path (k + 1) cls ls.tail
    else
      let p := if path.isEmpty then "the root" else String.intercalate ", " path.reverse
      let low := (IntGraph.clauseLow ops bs L cl : Rat) / IntGraph.unit
      some s!"claim {k} at the leaf at {p}: the backward bound leaves room for {showShort low}, \
        which must be above {-((IntGraph.weightsOf L cl).zip cl |>.map (·.1)).sum}; split more \
        or give better slopes"

/-- The first leaf that leaves room. -/
def intTreeWhy (ops : Array IOp) (cls : List (List Ineq)) :
    IntGraph.Boxes → List String → Tree → Option String
  | bs, path, .leaf ls =>
    if bs.any IntGraph.isEmpty then none else intLeafWhy ops bs path 0 cls ls
  | bs, path, .split i j v t0 t1 =>
    let lu := IntGraph.boxOf bs i
    match intTreeWhy ops cls (IntGraph.cutAt ops bs i j (at0 lu.1 j, v))
        (s!"node {i} entry {j} ≤ {v}" :: path) t0 with
    | some w => some w
    | none => intTreeWhy ops cls (IntGraph.cutAt ops bs i j (v + 1, at0 lu.2 j))
        (s!"node {i} entry {j} ≥ {v + 1}" :: path) t1
  | bs, path, .ranges t => intTreeWhy ops cls (IntGraph.ranges ops bs) path t

/-- Say why the check fails. -/
def intGraphWhy (Q : Query) (t : Tree) : Except String Unit := do
  for k in [0:Q.ops.size] do
    if let some bs := IntGraph.forward Q.ops Q.lo Q.hi k then
      if (IntGraph.forward Q.ops Q.lo Q.hi (k + 1)).isNone then
        throw (intStepWhy k bs (Q.ops.getD k default))
  if let some bs := IntGraph.forward Q.ops Q.lo Q.hi Q.ops.size then
    if let some w := intTreeWhy Q.ops Q.clauses bs [] t then throw (notProved w)

/-- The number of leaves of a tree. -/
def intLeaves : Tree → Nat
  | .leaf _ => 1
  | .split _ _ _ t0 t1 => intLeaves t0 + intLeaves t1
  | .ranges t => intLeaves t

/-- The names of the laws of a network, without repetition. -/
def intLawNames (ops : Array IOp) : List String :=
  (ops.toList.filterMap fun
    | .requant _ Ls _ => Ls[0]?.map Law.name
    | _ => none).eraseDups

/-- Validate a raw `quantized-graph-proof` certificate. -/
def verifyIntGraph (c : IntGraphLit) : Except String VerifiedIntGraph := do
  unless c.kind = "quantized-graph-proof" do
    throw s!"kind: expected \"quantized-graph-proof\", got \"{c.kind}\""
  let (Q, t, ss) ← readIntGraph c
  if hs : samplesOk Q.ops ss = true then
    if h : IntGraph.check Q t = true then
      return ⟨Q, t, ss, h, hs⟩
    else
      intGraphWhy Q t
      throw "the check failed"
  else
    for s in ss, i in [0:ss.length] do
      let y := IntGraph.out Q.ops s.1
      for a in y, b in s.2, j in [0:y.size] do
        unless a = b do
          throw s!"samples[{i}].output[{j}]: the network gives {a}, the sample says {b}: the \
            integers or the law are not those of the runtime"
    throw "samples: the network gives other outputs"

/-- `verifyIntGraph` of a certificate's JSON value. -/
def verifyIntGraphOfJson (j : Json) : Except String VerifiedIntGraph := do
  if let some ns := (j.getObjVal? "nodes").toOption.bind (·.getArr?.toOption) then
    checkIntOpFields ns
  let cert ← fromJson? (α := IntGraphLit) j
  verifyIntGraph cert

/-- Parse a JSON string and `verifyIntGraph` it. -/
def verifyIntGraphJson (s : String) : Except String VerifiedIntGraph := do
  let j ← Json.parse s
  verifyIntGraphOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CoreNeuralNetIntGraph

open Englib.Run Englib.Cert

/-- Checks `quantized-graph-proof` certificates. -/
def checkIntGraph : KindCheck := .json fun j => do
  let V ← verifyIntGraphOfJson j
  let n := V.Q.clauses.length
  let claim := if n = 1 then "the claim" else s!"each of the {n} claims"
  let laws := intLawNames V.Q.ops
  let k := intLeaves V.t
  let leaves := if k = 1 then "1 leaf" else s!"{k} leaves"
  let sm := V.samples.length
  let agree := if sm = 0 then "" else if sm = 1 then ", 1 recorded output reproduced"
    else s!", {sm} recorded outputs reproduced"
  pure ("proved",
    s!"  (every integer input in the box gives an output that meets {claim}, and no accumulator \
      overflows; {V.Q.ops.size} operations, {leaves}{agree}; ",
    (if laws.isEmpty then [] else
      [s!"the runtime requantises as {String.intercalate ", " laws} (its reference code)"]) ++
    ["the integers are those of the deployed network" ++ (if sm = 0 then
        " (samples with the outputs of the runtime would test it)" else ""),
      "how far the integer network is from the floating-point one is not part of the claim",
      "whether the network is an accurate model is a validation question"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "quantized-graph-proof", check := checkIntGraph,
    help := "  kind = quantized-graph-proof: linear claims on the outputs of an integer network\n" ++
      "    (int8 convolutions, residual additions, pooling; the rule of a named runtime)\n" }]

end Englib.Cert.Kinds.CoreNeuralNetIntGraph
