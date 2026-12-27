/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.NeuralNet.Graph.Defs

/-!
# Operators of ONNX as operations of a network graph: definitions

The definitions of `Englib.Core.NeuralNet.Onnx` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace NeuralNet

namespace Onnx

/-! ### Shapes -/

/-- The number of entries of a tensor of shape `s` (1 for a scalar, of shape `[]`). -/
def card (s : List Nat) : Nat := s.foldr (· * ·) 1

/-- `bcast` on shapes given with their last dimension first. -/
def bcastR : List Nat → List Nat → Nat → Nat
  | d :: ds, e :: es, k => (if e = 1 then 0 else k % d) + e * bcastR ds es (k / d)
  | _, _, _ => 0

/-- **Broadcasting**: for entry `k` (row-major) of a tensor of shape `out`, the entry of a tensor of
shape `s` that it reads. The shapes are aligned at their last dimensions; a dimension of `s` that is
1, or that is missing, is repeated. -/
def bcast (out s : List Nat) (k : Nat) : Nat := bcastR out.reverse s.reverse k

/-! ### Sparse rows -/

/-- The row `Σ_{l < n} w l · x_(ix l)`, without its zero weights. -/
def rowOf (n : Nat) (ix : Nat → Nat) (w : Nat → Rat) : Array (Nat × Rat) :=
  (Array.range n).filterMap fun l => let v := w l; if v = 0 then none else some (ix l, v)

/-! ### Products with a constant matrix -/

/-- `Y = α A' B' + β C`, with `A'` (`m × k`) the input `A` or its transpose, `B'` (`k × n`) the
constant `B` or its transpose, and `C` a constant broadcast to `m × n`: the operator `Gemm`. -/
structure Gemm where
  /-- The rows of the output. -/
  m : Nat
  /-- The length of the sums. -/
  k : Nat
  /-- The columns of the output. -/
  n : Nat
  /-- Whether the input is transposed. -/
  tA : Bool := false
  /-- Whether the constant is transposed. -/
  tB : Bool := false
  /-- The factor of the product. -/
  al : Rat := 1
  /-- The factor of the constant term. -/
  be : Rat := 0
  /-- The entries of `B`, row by row. -/
  B : Array Rat
  /-- The shape of `C`. -/
  cs : List Nat := []
  /-- The entries of `C`. -/
  C : Array Rat := #[]
  deriving Repr, Inhabited

/-- The position of `A'[i, l]` in the input. -/
def Gemm.ia (p : Gemm) (i l : Nat) : Nat := if p.tA then l * p.m + i else i * p.k + l

/-- The position of `B'[l, j]` in the constant. -/
def Gemm.ib (p : Gemm) (l j : Nat) : Nat := if p.tB then j * p.k + l else l * p.n + j

/-- `a · x`: `x` itself for a factor of 1, as nearly every `Gemm` has. -/
def scaled (a x : Rat) : Rat := if a = 1 then x else a * x

/-- The affine map of a `Gemm`. -/
def Gemm.toG (s : Nat) (p : Gemm) : GOp :=
  let c := p.cs.reverse
  .affine s
    ((Array.range (p.m * p.n)).map fun r =>
      rowOf p.k (p.ia (r / p.n)) fun l => scaled p.al (at0 p.B (p.ib l (r % p.n))))
    ((Array.range (p.m * p.n)).map fun r => p.be * at0 p.C (bcastR [p.n, p.m] c r))

/-! ### A factor and a term, with broadcasting -/

/-- `Y = s X + t`, entry by entry, with `X` and the constants `s` and `t` broadcast to the shape
`out`: the sums, differences, products and quotients with a constant, and a batch
normalisation. -/
structure Lin where
  /-- The shape of the output. -/
  out : List Nat
  /-- The shape of the input. -/
  xs : List Nat
  /-- The shape of the factors. -/
  ss : List Nat := []
  /-- The factors. -/
  s : Array Rat := #[1]
  /-- The shape of the terms. -/
  ts : List Nat := []
  /-- The terms. -/
  t : Array Rat := #[0]
  deriving Repr, Inhabited

/-- The affine map of a `Lin`. -/
def Lin.toG (src : Nat) (p : Lin) : GOp :=
  let o := p.out.reverse
  let x := p.xs.reverse
  let ss := p.ss.reverse
  let ts := p.ts.reverse
  .affine src
    ((Array.range (card p.out)).map fun r =>
      rowOf 1 (fun _ => bcastR o x r) fun _ => at0 p.s (bcastR o ss r))
    ((Array.range (card p.out)).map fun r => at0 p.t (bcastR o ts r))

/-! ### Windows over an image -/

/-- Windows of `kh × kw` entries, `dh` and `dw` apart, moved by `sh` and `sw` over an image of
`H × W` entries with `ph` rows added above it and `pw` columns on its left; `oH × oW` positions. -/
structure Win where
  /-- The rows of the image. -/
  H : Nat
  /-- The columns of the image. -/
  W : Nat
  /-- The rows of the output. -/
  oH : Nat
  /-- The columns of the output. -/
  oW : Nat
  /-- The rows of the window. -/
  kh : Nat
  /-- The columns of the window. -/
  kw : Nat
  /-- The step from a row of the output to the next. -/
  sh : Nat := 1
  /-- The step from a column of the output to the next. -/
  sw : Nat := 1
  /-- The distance between two rows of the window (its dilation). -/
  dh : Nat := 1
  /-- The distance between two columns of the window. -/
  dw : Nat := 1
  /-- The rows added above the image. -/
  ph : Nat := 0
  /-- The columns added on the left of the image. -/
  pw : Nat := 0
  deriving Repr, Inhabited

/-- Whether entry `(i, j)` of the window at `(y, x)` lies in the image, not in its padding. -/
def Win.inside (p : Win) (y x i j : Nat) : Bool :=
  decide (p.ph ≤ y * p.sh + i * p.dh) && decide (y * p.sh + i * p.dh < p.H + p.ph) &&
    decide (p.pw ≤ x * p.sw + j * p.dw) && decide (x * p.sw + j * p.dw < p.W + p.pw)

/-- The position in the input of entry `(i, j)` of the window at `(y, x)`, in channel `c`. -/
def Win.pos (p : Win) (c y x i j : Nat) : Nat :=
  (c * p.H + (y * p.sh + i * p.dh - p.ph)) * p.W + (x * p.sw + j * p.dw - p.pw)

/-- A two-dimensional convolution (`Conv` on one image): `O` output channels, each the sum over the
`C` input channels of its group, of the kernel times the window, plus a bias. -/
structure Conv extends Win where
  /-- The channels of a group. -/
  C : Nat
  /-- The output channels. -/
  O : Nat
  /-- The output channels of a group (`O` divided by the number of groups). -/
  Og : Nat
  /-- The kernel, in the order `[o, c, i, j]`. -/
  K : Array Rat
  /-- The biases of the output channels (none: 0). -/
  b : Array Rat := #[]
  deriving Repr, Inhabited

/-- The affine map of a convolution. -/
def Conv.toG (s : Nat) (p : Conv) : GOp :=
  let per := p.oH * p.oW
  .affine s
    ((Array.range (p.O * per)).map fun r =>
      let o := r / per
      let y := r / p.oW % p.oH
      let x := r % p.oW
      let g := o / p.Og * p.C
      rowOf (p.C * (p.kh * p.kw))
        (fun l => p.pos (g + l / (p.kh * p.kw)) y x (l / p.kw % p.kh) (l % p.kw))
        fun l => if p.inside y x (l / p.kw % p.kh) (l % p.kw) then
          at0 p.K (o * (p.C * (p.kh * p.kw)) + l) else 0)
    ((Array.range (p.O * per)).map fun r => at0 p.b (r / per))

/-- The entries of the input in the window `r` of a max pooling, without the padding. -/
def Win.group (p : Win) (r : Nat) : Array Nat :=
  let c := r / (p.oH * p.oW)
  let y := r / p.oW % p.oH
  let x := r % p.oW
  (Array.range (p.kh * p.kw)).filterMap fun l =>
    if p.inside y x (l / p.kw) (l % p.kw) then some (p.pos c y x (l / p.kw) (l % p.kw)) else none

/-! ### Operations -/

/-- **An operation of a network read from an ONNX file.** Each reads the vectors of earlier nodes,
by their index (node 0 is the input); a tensor is the vector of its entries, row-major. Its meaning
over the real numbers is `Op.evalR` in `Englib.Core.NeuralNet.Onnx`. -/
inductive Op where
  /-- A product with a constant matrix. -/
  | gemm (src : Nat) (p : Gemm)
  /-- A factor and a term, with broadcasting. -/
  | lin (src : Nat) (p : Lin)
  /-- A convolution. -/
  | conv (src : Nat) (p : Conv)
  /-- Entries taken from a tensor, each at a position of the input, or a constant: entry `k` is
  `x_j` for `some j` at `k`, and `t_k` for `none`. -/
  | pick (src : Nat) (ix : Array (Option Nat)) (t : Array Rat)
  /-- A max pooling of `c` channels. -/
  | pool (src : Nat) (c : Nat) (p : Win)
  /-- The rectified linear unit. -/
  | relu (src : Nat)
  /-- The leaky rectified linear unit of slope `a` below 0. -/
  | leaky (src : Nat) (a : Rat)
  /-- The sum of two vectors. -/
  | add (a b : Nat)
  /-- The logistic sigmoid. -/
  | sigmoid (src : Nat)
  /-- The hyperbolic tangent. -/
  | tanh (src : Nat)
  /-- The softmax of the whole vector. -/
  | softmax (src : Nat)
  deriving Repr, Inhabited

/-- **The operation of `Englib.Core.NeuralNet.Graph` that computes it** (`Op.toG_eval`). -/
def Op.toG : Op → GOp
  | .gemm s p => p.toG s
  | .lin s p => p.toG s
  | .conv s p => p.toG s
  | .pick s ix t =>
    .affine s
      (ix.map fun | some j => #[(j, 1)] | none => #[])
      ((Array.range ix.size).map fun k => if (ix.getD k none).isSome then 0 else at0 t k)
  | .pool s c p => .maxpool s ((Array.range (c * (p.oH * p.oW))).map p.group)
  | .relu s => .relu s
  | .leaky s a => .leaky s a
  | .add a b => .add a b
  | .sigmoid s => .sigmoid s
  | .tanh s => .tanh s
  | .softmax s => .softmax s

/-- The same operation in a graph where the node `s` of its own has the index `d + s`. -/
def Op.shift (d : Nat) : Op → Op
  | .gemm s p => .gemm (d + s) p
  | .lin s p => .lin (d + s) p
  | .conv s p => .conv (d + s) p
  | .pick s ix t => .pick (d + s) ix t
  | .pool s c p => .pool (d + s) c p
  | .relu s => .relu (d + s)
  | .leaky s a => .leaky (d + s) a
  | .add a b => .add (d + a) (d + b)
  | .sigmoid s => .sigmoid (d + s)
  | .tanh s => .tanh (d + s)
  | .softmax s => .softmax (d + s)

/-- The nodes that an operation reads. -/
def Op.reads : Op → List Nat
  | .gemm s _ | .lin s _ | .conv s _ | .pick s _ _ | .pool s _ _ | .relu s | .leaky s _
  | .sigmoid s | .tanh s | .softmax s => [s]
  | .add a b => [a, b]

/-! ### Several networks side by side -/

/-- A network of a property: its operations, on an input vector of its own, and the nodes whose
values the property may speak of. -/
structure Part where
  /-- Where each entry of its input vector is in the vector of all the inputs. -/
  ins : Array Nat
  /-- Its operations; node 0 is its input vector. -/
  ops : Array Op
  /-- The nodes that the property names, with their sizes, in the order of their declarations. -/
  outs : List (Nat × Nat)
  deriving Inhabited

/-- The operations of the networks one after the other, each after the operation that takes its
input from the vector of all inputs, and the nodes named with their new indices; `d` operations
stand before. -/
def layParts : Nat → List Part → List Op × List (Nat × Nat)
  | _, [] => ([], [])
  | d, p :: ps =>
    let r := layParts (d + 1 + p.ops.size) ps
    (.pick 0 (p.ins.map some) #[] :: p.ops.toList.map (·.shift (d + 1)) ++ r.1,
      p.outs.map (fun q => (d + 1 + q.1, q.2)) ++ r.2)

/-- The vector of `n` entries that is node `s`, of `m` entries, from position `o` on, and 0
elsewhere. -/
def placeOp (n o : Nat) (s m : Nat) : Op :=
  .pick s ((Array.range n).map fun k => if o ≤ k ∧ k < o + m then some (k - o) else none) #[]

/-- The operations that put nodes one after the other in a vector of `n` entries, from position `o`
on: `d` operations stand before, and node `d` holds what comes before position `o`. -/
def joinOps (n : Nat) : Nat → Nat → List (Nat × Nat) → List Op
  | _, _, [] => []
  | d, o, q :: qs => placeOp n o q.1 q.2 :: .add d (d + 1) :: joinOps n (d + 2) (o + q.2) qs

/-- The number of entries of a list of nodes with their sizes. -/
def total (qs : List (Nat × Nat)) : Nat := (qs.map (·.2)).sum

/-- **The networks of a property as one graph**: its input is the vector of all the inputs, and its
last node the vector of all the nodes named, one after the other. -/
def merge (ps : List Part) : List Op :=
  let r := layParts 0 ps
  let d := r.1.length
  match r.2 with
  | [] => r.1
  | q :: qs => r.1 ++ placeOp (total r.2) 0 q.1 q.2 :: joinOps (total r.2) (d + 1) q.2 qs

/-- Whether a network alone needs nothing around it: its input is the whole input, in order, and
the property names its last node only. -/
def Part.plain (n : Nat) (p : Part) : Bool :=
  p.ins == Array.range n && p.outs.map (·.1) == [p.ops.size]

/-- The graph of a property on `n` inputs in all: the network itself when it is alone, or
`merge`. -/
def graphOf (n : Nat) (ps : List Part) : List Op :=
  match ps with
  | [p] => if p.plain n then p.ops.toList else merge ps
  | _ => merge ps

end Onnx

end NeuralNet

end Englib
