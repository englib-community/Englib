/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.NeuralNet
public import Englib.Core.NeuralNet.Graph.Defs

/-!
# Certificates: bounds on the outputs of a network graph (JSON)

A `net-graph-bounds` certificate claims that a network, given as a list of operations, maps
every input of a box into a box of outputs:

```json
{ "kind": "net-graph-bounds",
  "nodes": [ { "op": "conv2d", "channels": 1, "height": 8, "width": 8,
               "kernel": [[[[...]]], ...], "bias": [...], "stride": [1, 1], "padding": [1, 1] },
             { "op": "scale", "channels": 4, "scale": [...], "shift": [...] },
             { "op": "relu" },
             { "op": "add", "inputs": [2, 3] },
             { "op": "maxpool2d", "channels": 4, "height": 8, "width": 8, "size": [2, 2] },
             { "op": "dense", "weights": [[...], ...], "bias": [...] } ],
  "inputLow": [...], "inputHigh": [...], "splits": [...],
  "outputLow": [...], "outputHigh": [...] }
```

Node 0 is the input; node `k + 1` is the output of `nodes[k]`, which reads node `input` (by
default the node just before it). The output of the network is its last node. The operations:
* `dense` (`weights`, `bias`), `sparse` (`rows` of `[index, weight]`, `bias`);
* `conv2d`: a 2-D convolution over `channels × height × width` (channel first, then rows),
  `kernel[o][c][i][j]`, `bias[o]`, `stride` and zero `padding` (default 1 and 0), with cross-
  correlation indexing (as in deep-learning libraries);
* `scale`: `y_k = scale_c x_k + shift_c`, channel `c` of entry `k` among `channels` equal
  blocks: a batch normalisation at inference, or any per-channel affine map;
* `relu`, `leakyRelu` (`slope`: any fraction; `x` above 0, `slope · x` below), `add`
  (`inputs`: two nodes of the same size);
* `maxpool2d`: the maximum over windows `size` with `stride` (default `size`), no padding;
* `maxpool`: output `k` is the maximum of the entries `groups[k]` of its input (each group
  nonempty, any indices of the input): max pooling of any shape, or the maximum of several
  entries;
* `globalMaxPool`: the maximum of each of `channels` equal blocks (global max pooling);
* `sigmoid`, `tanh`, `softmax` (over the whole vector, or over each row of `row` entries);
* `mul` (`inputs`: two nodes of the same size), entry by entry; `square`, `exp`, `sin`, `cos`, and
  `reciprocal`, refused where the interval of an input holds 0.

The checker expands `dense`, `sparse`, `conv2d` and `scale` into sparse affine maps and
`maxpool2d`, `globalMaxPool` into groups (`Englib.Core.NeuralNet.Graph`), then propagates boxes
through them, on each cell of an optional split of the input box. The network means its value
over the real numbers; `e^x` in the sigmoid, tanh and softmax is enclosed by
`Englib.Core.Elementary.Exp`. A leaky ReLU of a negative slope is not monotone: it is bounded by
its least value (at an end or at 0) and its greatest (at an end).

## Main definitions

* `Cert.GraphNetLit`, `Cert.VerifiedGraphNet`, `Cert.verifyGraphNetJson`.
* `Cert.conv2dRows`, `Cert.pool2dGroups`, `Cert.globalGroups`, `Cert.scaleRows`: the
  expansions.

## Main statements

* `Cert.VerifiedGraphNet.mem` (in `Englib.Cert.Core.NeuralNetGraph.Meaning`): **every input in
  the box gives outputs within the claimed bounds**.

## Tags

certificate, JSON, neural network, convolution, residual network, max pooling
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

open Englib.NeuralNet

/-- One operation of a network graph in JSON; which fields it needs depends on `op`. -/
structure GraphOpLit where
  /-- `"dense"`, `"sparse"`, `"conv2d"`, `"scale"`, `"relu"`, `"leakyRelu"`, `"add"`,
  `"maxpool2d"`, `"maxpool"`, `"globalMaxPool"`, `"sigmoid"`, `"tanh"`, `"softmax"`, `"mul"`,
  `"square"`, `"exp"`, `"reciprocal"`, `"sin"` or `"cos"`. -/
  op : String
  /-- The node it reads (default: the node just before it). -/
  input : Option Nat := none
  /-- The two nodes of an `add` or a `mul`. -/
  inputs : Option (Array Nat) := none
  /-- `dense`: weights, one row per output. -/
  weights : Option (Array (Array RatLit)) := none
  /-- `sparse`: rows of `[index, weight]`. -/
  rows : Option (Array (Array (Nat × RatLit))) := none
  /-- `conv2d`: the kernel, `[out][in][row][column]`. -/
  kernel : Option (Array (Array (Array (Array RatLit)))) := none
  /-- `dense`, `sparse`, `conv2d`: biases (one per output, one per output channel). -/
  bias : Option (Array RatLit) := none
  /-- `leakyRelu`: the slope below 0 (any fraction; usually between 0 and 1). -/
  slope : Option RatLit := none
  /-- `maxpool`: the indices of the input whose maximum is each output. -/
  groups : Option (Array (Array Nat)) := none
  /-- `conv2d`, `maxpool2d`, `scale`, `globalMaxPool`: the channels of the input. -/
  channels : Option Nat := none
  /-- `conv2d`, `maxpool2d`: the rows of the input image. -/
  height : Option Nat := none
  /-- `conv2d`, `maxpool2d`: the columns of the input image. -/
  width : Option Nat := none
  /-- `maxpool2d`: the window, `[rows, columns]`. -/
  size : Option (Array Nat) := none
  /-- `conv2d`, `maxpool2d`: the steps, `[rows, columns]`. -/
  stride : Option (Array Nat) := none
  /-- `conv2d`: the zero padding on each side, `[rows, columns]`. -/
  padding : Option (Array Nat) := none
  /-- `scale`: the factor of each channel. -/
  scale : Option (Array RatLit) := none
  /-- `scale`: the term added in each channel. -/
  shift : Option (Array RatLit) := none
  /-- `softmax`: the length of the rows, each with its own softmax (default: one row). -/
  row : Option Nat := none
  deriving FromJson, ToJson, Repr

/-- Raw (untrusted) `net-graph-bounds` certificate. -/
structure GraphNetLit where
  /-- Must be `"net-graph-bounds"`. -/
  kind : String
  /-- The operations, in order. -/
  nodes : Array GraphOpLit
  /-- Lower ends of the input box. -/
  inputLow : Array RatLit
  /-- Upper ends of the input box. -/
  inputHigh : Array RatLit
  /-- Number of equal parts along each input (default 1). -/
  splits : Option (Array Nat) := none
  /-- Claimed lower bounds of the outputs. -/
  outputLow : Array RatLit
  /-- Claimed upper bounds of the outputs. -/
  outputHigh : Array RatLit
  /-- Training inputs: if given, the input box must lie within their range. -/
  training : Option (Array (Array RatLit)) := none
  /-- Name of the network (for the report). -/
  name : Option String := none
  deriving FromJson, ToJson, Repr

/-- The rows of a 2-D convolution over `C × H × W` inputs (channel first, then rows), with the
kernel `K[o][c][i][j]`, steps `sh`, `sw` and zero padding `ph`, `pw`: output `(o, y, x)` is
`Σ_{c,i,j} K[o][c][i][j] · in[c][y·sh + i − ph][x·sw + j − pw]`, terms outside the image (in
the padding) and zero weights left out. Outputs are in the order `(o, y, x)`. -/
def conv2dRows (K : Array (Array (Array (Array Rat)))) (C H W sh sw ph pw : Nat) :
    Array (Array (Nat × Rat)) := Id.run do
  let kh := ((K.getD 0 #[]).getD 0 #[]).size
  let kw := (((K.getD 0 #[]).getD 0 #[]).getD 0 #[]).size
  let oh := (H + 2 * ph - kh) / sh + 1
  let ow := (W + 2 * pw - kw) / sw + 1
  let mut out : Array (Array (Nat × Rat)) := #[]
  for ko in K do
    for y in [0:oh] do
      for x in [0:ow] do
        let mut row : Array (Nat × Rat) := #[]
        for c in [0:C] do
          let kc := ko.getD c #[]
          for i in [0:kh] do
            let ki := kc.getD i #[]
            for j in [0:kw] do
              let w := ki.getD j 0
              let iy := y * sh + i
              let ix := x * sw + j
              if w != 0 && ph ≤ iy && iy < H + ph && pw ≤ ix && ix < W + pw then
                row := row.push ((c * H + (iy - ph)) * W + (ix - pw), w)
        out := out.push row
  out

/-- The groups of a 2-D max pooling over `C × H × W` inputs with windows `kh × kw` and steps
`sh`, `sw`, no padding: output `(c, y, x)` is the maximum of `in[c][y·sh + i][x·sw + j]` over
`i < kh`, `j < kw`. -/
def pool2dGroups (C H W kh kw sh sw : Nat) : Array (Array Nat) := Id.run do
  let oh := (H - kh) / sh + 1
  let ow := (W - kw) / sw + 1
  let mut out : Array (Array Nat) := #[]
  for c in [0:C] do
    for y in [0:oh] do
      for x in [0:ow] do
        let mut g : Array Nat := #[]
        for i in [0:kh] do
          for j in [0:kw] do
            g := g.push ((c * H + y * sh + i) * W + x * sw + j)
        out := out.push g
  out

/-- The groups of a global max pooling of `n` entries in `C` equal blocks: block `c` is the
entries `c · (n / C), …, (c + 1) · (n / C) − 1`. -/
def globalGroups (n C : Nat) : Array (Array Nat) :=
  let per := n / C
  (Array.range C).map fun c => (Array.range per).map (c * per + ·)

/-- The rows and terms of a per-channel affine map on `n` entries in `C` equal blocks:
`y_k = s_c x_k + t_c`, `c = k / (n / C)`. -/
def scaleRows (s t : Array Rat) (n C : Nat) : Array (Array (Nat × Rat)) × Array Rat :=
  let per := n / C
  ((Array.range n).map fun k => #[(k, s.getD (k / per) 0)],
    (Array.range n).map fun k => t.getD (k / per) 0)

/-- Whether one cell passes: every operation met its conditions and the propagated box of the
output lies inside the claimed one. -/
def graphCellOk (ops : List GOp) (c : List Rat × List Rat) (A B : List Rat) : Bool :=
  let r := gBounds ops c.1.toArray c.2.toArray
  r.1 && decide (Within r.2.1.toList r.2.2.toList A B)

/-- The check: one positive split per input, and every cell passes. -/
def GraphNetCheck (ops : List GOp) (l u : List Rat) (ks : List Nat) (A B : List Rat) : Prop :=
  ks.length = l.length ∧ (∀ k ∈ ks, 0 < k) ∧ ∀ c ∈ cells l u ks, graphCellOk ops c A B = true

instance (ops : List GOp) (l u : List Rat) (ks : List Nat) (A B : List Rat) :
    Decidable (GraphNetCheck ops l u ks A B) := by
  unfold GraphNetCheck; infer_instance

/-- A verified `net-graph-bounds` certificate. -/
structure VerifiedGraphNet where
  /-- The operations. -/
  ops : List GOp
  /-- Input box, lower ends. -/
  l : List Rat
  /-- Input box, upper ends. -/
  u : List Rat
  /-- Splits. -/
  ks : List Nat
  /-- Claimed output bounds, lower. -/
  A : List Rat
  /-- Claimed output bounds, upper. -/
  B : List Rat
  /-- Whether the training range was checked. -/
  trained : Bool
  /-- **Proof** of the check. -/
  ok : GraphNetCheck ops l u ks A B

/-- A pair of sizes from an optional field, or a default. -/
def pairOr (name : String) (a : Option (Array Nat)) (d : Nat × Nat) : Except String (Nat × Nat) :=
  match a with
  | none => pure d
  | some #[p, q] => pure (p, q)
  | some _ => throw s!"{name}: two values expected, [rows, columns]"

/-- A required field. -/
def need {α : Type} (name : String) : Option α → Except String α
  | some a => pure a
  | none => throw s!"{name}: required for this operation"

/-- Check the image shape `C × H × W` of an operation against the size of its input. -/
def imageShape (name : String) (o : GraphOpLit) (n : Nat) : Except String (Nat × Nat × Nat) := do
  let C ← need s!"{name}.channels" o.channels
  let H ← need s!"{name}.height" o.height
  let W ← need s!"{name}.width" o.width
  unless C * H * W = n do
    throw s!"{name}: channels × height × width = {C * H * W}, but the input has {n} entries"
  unless 0 < C ∧ 0 < H ∧ 0 < W do throw s!"{name}: channels, height and width at least 1"
  pure (C, H, W)

/-- Read one operation, given the sizes of the nodes before it: the operation and the size of
its output. -/
def readOp (k : Nat) (o : GraphOpLit) (sizes : Array Nat) : Except String (GOp × Nat) := do
  let name := s!"nodes[{k}]"
  let src := o.input.getD k
  unless src < sizes.size do throw s!"{name}.input: node {src} is not before it"
  let n := sizes.getD src 0
  match o.op with
  | "dense" =>
    let W ← need s!"{name}.weights" o.weights
    let b ← need s!"{name}.bias" o.bias
    unless 0 < W.size do throw s!"{name}.weights: at least one row"
    for row in W, r in [0:W.size] do checkVector s!"{name}.weights[{r}]" row n
    checkVector s!"{name}.bias" b W.size
    let rows := W.map fun row =>
      ((Array.range row.size).zip (row.map RatLit.toRat)).filter (·.2 != 0)
    pure (.affine src rows (b.map RatLit.toRat), W.size)
  | "sparse" =>
    let R ← need s!"{name}.rows" o.rows
    let b ← need s!"{name}.bias" o.bias
    checkVector s!"{name}.bias" b R.size
    for row in R, r in [0:R.size] do
      for p in row do
        unless p.1 < n do throw s!"{name}.rows[{r}]: index {p.1} outside the {n} inputs"
        if p.2.den == 0 then throw s!"{name}.rows[{r}]: zero denominator"
    pure (.affine src (R.map (·.map fun p => (p.1, p.2.toRat))) (b.map RatLit.toRat), R.size)
  | "conv2d" =>
    let (C, H, W) ← imageShape name o n
    let K ← need s!"{name}.kernel" o.kernel
    let b ← need s!"{name}.bias" o.bias
    unless 0 < K.size do throw s!"{name}.kernel: at least one output channel"
    let kh := ((K.getD 0 #[]).getD 0 #[]).size
    let kw := (((K.getD 0 #[]).getD 0 #[]).getD 0 #[]).size
    unless 0 < kh ∧ 0 < kw do throw s!"{name}.kernel: an empty window"
    for ko in K, a in [0:K.size] do
      unless ko.size = C do throw s!"{name}.kernel[{a}]: {C} input channels expected"
      for kc in ko, c in [0:C] do
        unless kc.size = kh do throw s!"{name}.kernel[{a}][{c}]: {kh} rows expected"
        for ki in kc, i in [0:kh] do
          checkVector s!"{name}.kernel[{a}][{c}][{i}]" ki kw
    checkVector s!"{name}.bias" b K.size
    let (sh, sw) ← pairOr s!"{name}.stride" o.stride (1, 1)
    let (ph, pw) ← pairOr s!"{name}.padding" o.padding (0, 0)
    unless 0 < sh ∧ 0 < sw do throw s!"{name}.stride: at least 1"
    unless kh ≤ H + 2 * ph ∧ kw ≤ W + 2 * pw do
      throw s!"{name}.kernel: larger than the padded image"
    let rows := conv2dRows (K.map (·.map (·.map (·.map RatLit.toRat)))) C H W sh sw ph pw
    let per := rows.size / K.size
    let bias := (Array.range rows.size).map fun r => (b.getD (r / per) ⟨0, 1⟩).toRat
    pure (.affine src rows bias, rows.size)
  | "scale" =>
    let C ← need s!"{name}.channels" o.channels
    let s ← need s!"{name}.scale" o.scale
    let t ← need s!"{name}.shift" o.shift
    unless 0 < C ∧ n % C = 0 do
      throw s!"{name}.channels: {C} does not divide the {n} entries of its input"
    checkVector s!"{name}.scale" s C
    checkVector s!"{name}.shift" t C
    let (rows, bias) := scaleRows (s.map RatLit.toRat) (t.map RatLit.toRat) n C
    pure (.affine src rows bias, n)
  | "relu" => pure (.relu src, n)
  | "sigmoid" => pure (.sigmoid src, n)
  | "tanh" => pure (.tanh src, n)
  | "softmax" => match o.row with
    | none => pure (.softmax src, n)
    | some r =>
      unless 0 < r ∧ n % r = 0 do
        throw s!"{name}.row: {r} does not divide the {n} entries of its input"
      pure (.softrows src r, n)
  | "square" => pure (.square src, n)
  | "exp" => pure (.exp src, n)
  | "reciprocal" => pure (.recip src, n)
  | "sin" => pure (.sin src, n)
  | "cos" => pure (.cos src, n)
  | "leakyRelu" =>
    let a ← need s!"{name}.slope" o.slope
    if a.den == 0 then throw s!"{name}.slope: zero denominator"
    pure (.leaky src a.toRat, n)
  | "add" | "mul" =>
    let some #[a, b] := o.inputs | throw s!"{name}.inputs: two nodes expected"
    unless a < sizes.size ∧ b < sizes.size do throw s!"{name}.inputs: a node not before it"
    unless sizes.getD a 0 = sizes.getD b 0 do
      throw s!"{name}.inputs: nodes {a} and {b} have {sizes.getD a 0} and {sizes.getD b 0} \
        entries"
    pure (if o.op == "add" then .add a b else .mul a b, sizes.getD a 0)
  | "maxpool2d" =>
    let (C, H, W) ← imageShape name o n
    let (kh, kw) ← pairOr s!"{name}.size" o.size (0, 0)
    let (sh, sw) ← pairOr s!"{name}.stride" o.stride (kh, kw)
    unless 0 < kh ∧ 0 < kw ∧ kh ≤ H ∧ kw ≤ W do
      throw s!"{name}.size: a window of at least 1 × 1 within the image expected"
    unless 0 < sh ∧ 0 < sw do throw s!"{name}.stride: at least 1"
    let g := pool2dGroups C H W kh kw sh sw
    pure (.maxpool src g, g.size)
  | "maxpool" =>
    let G ← need s!"{name}.groups" o.groups
    unless 0 < G.size do throw s!"{name}.groups: at least one group"
    for g in G, r in [0:G.size] do
      unless 0 < g.size do throw s!"{name}.groups[{r}]: empty (at least one index)"
      for i in g do
        unless i < n do throw s!"{name}.groups[{r}]: index {i} outside the {n} inputs"
    pure (.maxpool src G, G.size)
  | "globalMaxPool" =>
    let C ← need s!"{name}.channels" o.channels
    unless 0 < C ∧ n % C = 0 ∧ C ≤ n do
      throw s!"{name}.channels: {C} does not divide the {n} entries of its input"
    let g := globalGroups n C
    pure (.maxpool src g, g.size)
  | other => throw s!"{name}.op: unknown operation \"{other}\""

/-- Read operations `k, k + 1, …`, given the sizes of the nodes before them and the operations read
so far (`pre` may refuse one, from its name). The list is used up on the way: each operation takes
over the memory of the weights that it was read from. -/
def readOps (pre : Nat → String → Except String Unit) :
    Nat → List GraphOpLit → Array Nat → Array GOp → Except String (Array GOp × Array Nat)
  | _, [], sizes, ops => pure (ops, sizes)
  | k, o :: os, sizes, ops => do
    pre k o.op
    let (op, m) ← readOp k o sizes
    readOps pre (k + 1) os (sizes.push m) (ops.push op)

/-- Say why a cell fails: the first output bound outside the claim. -/
def graphWhy (ops : List GOp) (c : List Rat × List Rat) (A B : List Rat) :
    Except String Unit := do
  let cell := s!"the cell from {c.1.map showShort} to {c.2.map showShort}"
  let r := gBounds ops c.1.toArray c.2.toArray
  unless r.1 do
    throw s!"on {cell}, an operation failed its conditions (the reciprocal of an interval that \
      holds 0?)"
  for a in r.2.1, b in r.2.2, alo in A, bhi in B, j in [0:A.length] do
    unless decide (alo ≤ a) do
      throw s!"outputLow[{j}]: the propagated bound {showShort a} on {cell} is below the \
        claimed {showShort alo}; a finer split (splits) may tighten it"
    unless decide (b ≤ bhi) do
      throw s!"outputHigh[{j}]: the propagated bound {showShort b} on {cell} is above the \
        claimed {showShort bhi}; a finer split (splits) may tighten it"

/-- Validate a raw `net-graph-bounds` certificate. -/
def verifyGraphNet (c : GraphNetLit) : Except String VerifiedGraphNet := do
  unless c.kind = "net-graph-bounds" do
    throw s!"kind: expected \"net-graph-bounds\", got \"{c.kind}\""
  let n := c.inputLow.size
  unless 0 < n do throw "inputLow: at least one input"
  unless 0 < c.nodes.size do throw "nodes: at least one operation"
  checkVector "inputLow" c.inputLow n
  checkVector "inputHigh" c.inputHigh n
  let nodes := c.nodes.toList
  -- the certificate lets go of the operations, so that `readOps` can use their memory
  let c := { c with nodes := #[] }
  let (ops, sizes) ← readOps (fun _ _ => pure ()) 0 nodes #[n] #[]
  let width := sizes.back!
  checkVector "outputLow" c.outputLow width
  checkVector "outputHigh" c.outputHigh width
  let l := ratList c.inputLow
  let u := ratList c.inputHigh
  for a in l, b in u, j in [0:n] do
    unless decide (a ≤ b) do throw s!"inputHigh[{j}]: {showShort b} is below inputLow[{j}]"
  let ks := (c.splits.getD (Array.replicate n 1)).toList
  unless ks.length = n do throw s!"splits: {ks.length} values for {n} inputs"
  unless ks.all (0 < ·) do throw "splits: every value must be at least 1"
  let trained ← match c.training with
    | none => pure false
    | some t => do
      let train := t.toList.map ratList
      unless decide (TrainingCovers train l u) do
        throw "inputLow, inputHigh: the box goes outside the range of the training inputs \
          (a network is not validated there)"
      pure true
  let A := ratList c.outputLow
  let B := ratList c.outputHigh
  if hok : GraphNetCheck ops.toList l u ks A B then
    pure ⟨ops.toList, l, u, ks, A, B, trained, hok⟩
  else
    for cell in cells l u ks do graphWhy ops.toList cell A B
    throw "internal: bounds"

/-- `verifyGraphNet` of a certificate's JSON value. -/
def verifyGraphNetOfJson (j : Json) : Except String VerifiedGraphNet := do
  let cert ← fromJson? (α := GraphNetLit) j
  verifyGraphNet cert

/-- Parse a JSON string and `verifyGraphNet` it. -/
def verifyGraphNetJson (s : String) : Except String VerifiedGraphNet := do
  let j ← Json.parse s
  verifyGraphNetOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CoreNeuralNetGraph

open Englib.Run Englib.Cert

/-- Checks `net-graph-bounds` certificates. -/
def checkGraphNet : KindCheck := .json fun j => do
  let V ← verifyGraphNetOfJson j
  pure ("bounded",
    s!"  ({V.ops.length} operations, \
      {(Englib.NeuralNet.cells V.l V.u V.ks).length} cells\
      {if V.trained then "; within the training range" else ""}; ",
    ["the network means its value over the real numbers: rounding in floating point is not \
        included",
      "the operations are those of the deployed network (the checker trusts them)",
      "whether the network is an accurate model is a validation question"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "net-graph-bounds", check := checkGraphNet }]

end Englib.Cert.Kinds.CoreNeuralNetGraph
