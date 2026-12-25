/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.NeuralNet.Graph.Defs
public import Englib.Core.NeuralNet.Rounded.Defs

/-!
# Network graphs run in floating point: definitions

The definitions of `Englib.Core.NeuralNet.GraphFloat` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace NeuralNet

open _root_.Englib.Float (Fmt qabs upQ downQ)

/-- The larger of `|p|` and `|q|`: a bound on `|x|` for every `x` between `p` and `q`. -/
def amax (p q : Rat) : Rat := max (qabs p) (qabs q)

/-! ### Sums of two vectors -/

/-- The error of the rounding in `P.acc` of a sum `s` with `|s| ≤ M`: `u M + η`. -/
def addErr1 (P : Prec) (M : Rat) : Rat := P.acc.u * M + P.acc.eta

/-- The bound on the error of one entry of a sum of two vectors, `|s| ≤ M`: rounded in `P.acc`
(error `E₁ = addErr1`), then in `P.out` if there is one: `E₁ + u'' (M + E₁) + η''`. -/
def addErr (P : Prec) (M : Rat) : Rat :=
  let E1 := addErr1 P M
  E1 + (fmtOr P.out (M + E1)).u * (M + E1) + (fmtOr P.out (M + E1)).eta

/-- The conditions of `addErr`: `u` and `η` of each format at least 0, and neither rounding can
overflow (`M` at most the largest number of `P.acc`, `M + E₁` of `P.out`). -/
def addOk (P : Prec) (M : Rat) : Bool :=
  let E1 := addErr1 P M
  let Fo := fmtOr P.out (M + E1)
  decide (0 ≤ P.acc.u) && decide (0 ≤ P.acc.eta) && decide (M ≤ P.acc.max) &&
    decide (0 ≤ Fo.u) && decide (0 ≤ Fo.eta) && decide (M + E1 ≤ Fo.max)

/-- The lower bound of an entry of a sum as run, its exact range being `[lo, hi]`. -/
def addLo (P : Prec) (lo hi : Rat) : Rat := downQ (lo - addErr P (amax lo hi))

/-- The upper bound of an entry of a sum as run, its exact range being `[lo, hi]`. -/
def addHi (P : Prec) (lo hi : Rat) : Rat := upQ (hi + addErr P (amax lo hi))

/-! ### Leaky ReLU -/

/-- Whether the product `a x` of a leaky ReLU is exact in floating point: for the slopes 0 and
1 (`0 · x = 0`, `1 · x = x`). For other slopes the product is rounded. -/
def leakyExact (a : Rat) : Bool := a == 0 || a == 1

/-- The bound on the error of the product `a x` of a leaky ReLU, `lo ≤ x < 0`, rounded as an
entry of a sum (in `P.acc`, then in `P.out` if there is one): `addErr P |a lo|` (as
`|a x| ≤ |a lo|`), and 0 if `lo ≥ 0` (no input below 0, nothing rounded). -/
def leakyErr (P : Prec) (a lo : Rat) : Rat := if lo < 0 then addErr P (qabs (a * lo)) else 0

/-- The lower bound of a leaky ReLU of slope `a` as run, its input in `[lo, hi]`: the exact
lower bound `leakyLo`, less the rounding error unless the product is exact. -/
def leakyLoF (P : Prec) (a lo hi : Rat) : Rat :=
  if leakyExact a then leakyLo a lo hi else downQ (leakyLo a lo hi - leakyErr P a lo)

/-- The upper bound of a leaky ReLU of slope `a` as run, its input in `[lo, hi]`: the exact
upper bound `leakyHi`, plus the rounding error unless the product is exact. -/
def leakyHiF (P : Prec) (a lo hi : Rat) : Rat :=
  if leakyExact a then leakyHi a lo hi else upQ (leakyHi a lo hi + leakyErr P a lo)

/-- The conditions of a leaky ReLU as run: nothing if the product is exact, otherwise those of
`addOk` for a product at most `|a lo|` in magnitude (`u` and `η` at least 0, no overflow). -/
def leakyOkF (P : Prec) (a lo _hi : Rat) : Bool :=
  leakyExact a || addOk P (qabs (a * lo))

/-! ### Sparse rows -/

/-- The weights of a sparse row. -/
def rowW (ps : List (Nat × Rat)) : List Rat := ps.map (·.2)

/-- The entries of `v` a sparse row reads, in its order. -/
def rowX (ps : List (Nat × Rat)) (v : Array Rat) : List Rat := ps.map fun p => at0 v p.1

/-! ### The graph -/

/-- The conditions of an operation run in floating point with the precisions `P`: every row of
an affine map meets `rowOk`, every entry of a sum `addOk` (and the two vectors have the same
length), every entry of a leaky ReLU `leakyOkF`, every group of a max pooling is nonempty.
**The sigmoid, tanh and softmax are refused** (`false`): their value in floating point depends
on the library's exponential, whose accuracy is not proved here. -/
def GOp.okF (P : Prec) (bs : Array (Array Rat × Array Rat)) : GOp → Bool
  | .affine s rows b =>
    (rows.toList.zip b.toList).all fun r =>
      rowOk P (rowW r.1.toList) r.2 (rowX r.1.toList (nodeB bs s).1)
        (rowX r.1.toList (nodeB bs s).2)
  | .relu _ => true
  | .leaky s a =>
    (List.zipWith (leakyOkF P a) (nodeB bs s).1.toList (nodeB bs s).2.toList).all id
  | .add a b =>
    (nodeB bs a).1.size == (nodeB bs b).1.size &&
      (List.zipWith (fun lo hi => addOk P (amax lo hi))
        (List.zipWith (· + ·) (nodeB bs a).1.toList (nodeB bs b).1.toList)
        (List.zipWith (· + ·) (nodeB bs a).2.toList (nodeB bs b).2.toList)).all id
  | .maxpool _ groups => groups.all (·.size > 0)
  | .sigmoid _ | .tanh _ | .softmax _ => false

/-- The box of an operation's output as run in floating point, from the boxes of the nodes
before it: the exact box of `GOp.box`, widened by the rounding errors (affine rows: `rowLo`,
`rowHi`; sums: `addLo`, `addHi`; leaky ReLU: `leakyLoF`, `leakyHiF`); ReLU and max pooling are
exact. The sigmoid, tanh and softmax get an empty box (`GOp.okF` refuses them). -/
def GOp.boxF (P : Prec) (bs : Array (Array Rat × Array Rat)) : GOp → Array Rat × Array Rat
  | .affine s rows b =>
    ((List.zipWith (fun row bi => rowLo P (rowW row.toList) bi
        (rowX row.toList (nodeB bs s).1) (rowX row.toList (nodeB bs s).2))
        rows.toList b.toList).toArray,
      (List.zipWith (fun row bi => rowHi P (rowW row.toList) bi
        (rowX row.toList (nodeB bs s).1) (rowX row.toList (nodeB bs s).2))
        rows.toList b.toList).toArray)
  | .relu s => ((nodeB bs s).1.map (max 0), (nodeB bs s).2.map (max 0))
  | .leaky s a =>
    ((List.zipWith (leakyLoF P a) (nodeB bs s).1.toList (nodeB bs s).2.toList).toArray,
      (List.zipWith (leakyHiF P a) (nodeB bs s).1.toList
        (nodeB bs s).2.toList).toArray)
  | .add a b =>
    let lo := List.zipWith (· + ·) (nodeB bs a).1.toList (nodeB bs b).1.toList
    let hi := List.zipWith (· + ·) (nodeB bs a).2.toList (nodeB bs b).2.toList
    ((List.zipWith (addLo P) lo hi).toArray, (List.zipWith (addHi P) lo hi).toArray)
  | .maxpool s groups => (groups.map (gmax (nodeB bs s).1), groups.map (gmax (nodeB bs s).2))
  | .sigmoid _ | .tanh _ | .softmax _ => (#[], #[])

/-- One step of the propagation: the flag and the boxes so far, with the conditions and the
box of one more operation. -/
def gStepF (P : Prec) (r : Bool × Array (Array Rat × Array Rat)) (op : GOp) :
    Bool × Array (Array Rat × Array Rat) :=
  (r.1 && op.okF P r.2, r.2.push (op.boxF P r.2))

/-- Interval propagation through the graph as run in floating point: whether every operation
met its conditions, and the boxes of all the nodes. -/
def gBoxesF (P : Prec) (ops : List GOp) (l u : Array Rat) :
    Bool × Array (Array Rat × Array Rat) :=
  ops.foldl (gStepF P) (true, #[(l, u)])

/-- The box of the output of a network graph run in floating point over the input box
`[l, u]`, and whether every operation met its conditions. -/
def gBoundsF (P : Prec) (ops : List GOp) (l u : Array Rat) : Bool × Array Rat × Array Rat :=
  let r := gBoxesF P ops l u
  (r.1, (nodeB r.2 ops.length).1, (nodeB r.2 ops.length).2)

end NeuralNet

end Englib
