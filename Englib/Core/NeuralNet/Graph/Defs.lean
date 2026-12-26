/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.NeuralNet.Defs
public import Englib.Core.Elementary.ExpInt.Defs
public import Englib.Core.NeuralNet.TrigLine.Defs

/-!
# Networks as graphs of operations: definitions

The definitions of `Englib.Core.NeuralNet.Graph` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace NeuralNet

/-- An operation of a network graph. Each reads the vectors of earlier nodes, by their index
(node 0 is the input):
* `affine src rows b`: `y_i = b_i + Σ_{(j, w) ∈ rows_i} w · x_j`, with sparse rows (a dense or a
  convolution layer, a folded batch normalisation);
* `relu src`: `max(0, x)`;
* `leaky src a`: `x` if `x ≥ 0`, otherwise `a x` (a leaky ReLU for `0 ≤ a < 1`; any rational
  slope is allowed: `a > 1` is still increasing, `a < 0` is not monotone, `a = −1` is `|x|`);
* `add a b`: the sum of two vectors (a residual connection);
* `maxpool src groups`: `y_k = max_{j ∈ groups_k} x_j` (max pooling; each group nonempty);
* `sigmoid src`: `1 / (1 + e^(−x))`; `tanh src`: `tanh x`;
* `softmax src`: `y_i = e^(x_i) / Σ_j e^(x_j)`;
* `softrows src n`: the softmax of each row of `n` entries, one row after the other (the last axis
  of an attention's scores);
* `mul a b`: the products of the entries of two vectors, one by one (a matrix product is an affine
  map that copies the entries, a `mul`, and an affine map that sums); `square src`: `x²`, whose
  bounds are tighter than those of `mul` with the same node twice;
* `exp src`: `e^x`; `recip src`: `1 / x`, only where the box of `x` leaves out 0;
* `sin src`, `cos src`: sine and cosine, in radians.

The meaning of each, over the real numbers, is `GOp.evalR` in `Englib.Core.NeuralNet.Graph`. -/
inductive GOp where
  /-- An affine map with sparse rows of `(index, weight)`. -/
  | affine (src : Nat) (rows : Array (Array (Nat × Rat))) (b : Array Rat)
  /-- The rectified linear unit. -/
  | relu (src : Nat)
  /-- The leaky rectified linear unit of slope `a` below 0. -/
  | leaky (src : Nat) (a : Rat)
  /-- The sum of two vectors. -/
  | add (a b : Nat)
  /-- The maximum over each group of indices. -/
  | maxpool (src : Nat) (groups : Array (Array Nat))
  /-- The logistic sigmoid. -/
  | sigmoid (src : Nat)
  /-- The hyperbolic tangent. -/
  | tanh (src : Nat)
  /-- The softmax of the whole vector. -/
  | softmax (src : Nat)
  /-- The softmax of each row of `n` entries. -/
  | softrows (src n : Nat)
  /-- The product of two vectors, entry by entry. -/
  | mul (a b : Nat)
  /-- The square. -/
  | square (src : Nat)
  /-- The exponential. -/
  | exp (src : Nat)
  /-- The reciprocal. -/
  | recip (src : Nat)
  /-- The sine. -/
  | sin (src : Nat)
  /-- The cosine. -/
  | cos (src : Nat)
  deriving Repr, Inhabited

/-- The nodes that an operation reads. -/
def reads : GOp → List Nat
  | .affine s _ _ | .relu s | .leaky s _ | .maxpool s _ | .sigmoid s | .tanh s | .softmax s
  | .softrows s _ | .square s | .exp s | .recip s | .sin s | .cos s => [s]
  | .add a b | .mul a b => [a, b]

/-- The entry `j` of a vector, 0 outside it. -/
def at0 {α : Type} [Zero α] (x : Array α) (j : Nat) : α := x.getD j 0

/-- The least value of a sparse row times a vector of the box `[l, u]`. -/
def sdotLo (row : Array (Nat × Rat)) (l u : Array Rat) : Rat :=
  row.foldl (fun s p => s + (if 0 ≤ p.2 then p.2 * at0 l p.1 else p.2 * at0 u p.1)) 0

/-- The greatest value of a sparse row times a vector of the box `[l, u]`. -/
def sdotHi (row : Array (Nat × Rat)) (l u : Array Rat) : Rat :=
  row.foldl (fun s p => s + (if 0 ≤ p.2 then p.2 * at0 u p.1 else p.2 * at0 l p.1)) 0

/-- The leaky rectified linear unit of slope `a`. -/
def leakyR (a x : Rat) : Rat := if 0 ≤ x then x else a * x

/-- The least value of the leaky ReLU of slope `a` over `[lo, hi]`: `leakyR a lo` if `a ≥ 0`,
as it is then increasing; otherwise (it decreases below 0 and increases above) `lo` if
`lo ≥ 0`, `a · hi` if `hi ≤ 0`, else its value 0 at 0. -/
def leakyLo (a lo hi : Rat) : Rat :=
  if 0 ≤ a then leakyR a lo else if 0 ≤ lo then lo else if hi ≤ 0 then a * hi else 0

/-- The greatest value of the leaky ReLU of slope `a` over `[lo, hi]`: `leakyR a hi` if `a ≥ 0`,
otherwise the greater of its values at the two ends (it is then convex). -/
def leakyHi (a lo hi : Rat) : Rat :=
  if 0 ≤ a then leakyR a hi else max (leakyR a lo) (leakyR a hi)

/-- The maximum of a vector over a group of indices (0 for an empty group). -/
def gmax (x : Array Rat) (g : Array Nat) : Rat :=
  match g.toList with
  | [] => 0
  | j :: js => js.foldl (fun m k => max m (at0 x k)) (at0 x j)

/-- A fraction above `e^q` (`ExpInt.expHi`, in integers). -/
def expUp (q : Rat) : Rat := ExpInt.expHi q

/-- A fraction at least 0 below `e^q` (`ExpInt.expLo`, in integers). -/
def expDn (q : Rat) : Rat := ExpInt.expLo q

/-- A lower bound of the sigmoid at `a`, so of the sigmoid of every `x ≥ a`:
`1 / (1 + expUp (−a))`. -/
def sigLo (a : Rat) : Rat := 1 / (1 + expUp (-a))

/-- An upper bound of the sigmoid at `b`, so of the sigmoid of every `x ≤ b`:
`1 / (1 + expDn (−b))`. -/
def sigHi (b : Rat) : Rat := 1 / (1 + expDn (-b))

/-- The sum `Σ_{j < n} f j`. -/
def rsum (n : Nat) (f : Nat → Rat) : Rat := (List.range n).foldl (fun s j => s + f j) 0

/-- The lower ends of the softmax over the box `[l, u]` of `n` entries: entry `i` is at least
`1 / (1 + expUp (−l_i) · Σ_{j ≠ i} expUp (u_j))`. -/
def softLo (l u : Array Rat) : Array Rat :=
  let SU := rsum l.size fun j => expUp (at0 u j)
  (Array.range l.size).map fun i =>
    1 / (1 + expUp (-at0 l i) * (SU - expUp (at0 u i)))

/-- The upper ends of the softmax over the box `[l, u]`: entry `i` is at most `1 / D` with
`D = 1 + expDn (−u_i) · Σ_{j ≠ i} expDn (l_j)`, or 1 if `D` is not positive. -/
def softHi (l u : Array Rat) : Array Rat :=
  let SL := rsum l.size fun j => expDn (at0 l j)
  (Array.range l.size).map fun i =>
    let D := 1 + expDn (-at0 u i) * (SL - expDn (at0 l i))
    if 0 < D then 1 / D else 1

/-- Row `k` of a vector cut into rows of `n` entries. -/
def rowAt {α : Type} [Zero α] (n : Nat) (x : Array α) (k : Nat) : Array α :=
  (Array.range n).map fun j => at0 x (k * n + j)

/-- A vector of `m` entries made of rows of `n` entries: entry `i` is entry `i % n` of row
`i / n`. -/
def ofRows {α : Type} [Zero α] (n m : Nat) (row : Nat → Array α) : Array α :=
  let rows := (Array.range (m / n + 1)).map row
  (Array.range m).map fun i => at0 (rows.getD (i / n) #[]) (i % n)

/-- The least product `t s` for `t ∈ [a, b]`, `s ∈ [c, d]`. -/
def imulLo (a b c d : Rat) : Rat := min (min (a * c) (a * d)) (min (b * c) (b * d))

/-- The greatest product `t s` for `t ∈ [a, b]`, `s ∈ [c, d]`. -/
def imulHi (a b c d : Rat) : Rat := max (max (a * c) (a * d)) (max (b * c) (b * d))

/-- The least square over `[lo, hi]`: 0 if 0 is inside. -/
def sqLo (lo hi : Rat) : Rat := if 0 ≤ lo then lo * lo else if hi ≤ 0 then hi * hi else 0

/-- The greatest square over `[lo, hi]`: at an end. -/
def sqHi (lo hi : Rat) : Rat := max (lo * lo) (hi * hi)

/-- Whether an interval leaves out 0. -/
def noZero (lo hi : Rat) : Bool := decide (0 < lo) || decide (hi < 0)

/-- The box of node `i`, empty if there is none. -/
def nodeB (bs : Array (Array Rat × Array Rat)) (i : Nat) : Array Rat × Array Rat :=
  bs.getD i (#[], #[])

/-- The conditions of an operation on the sizes of the vectors that it reads: nonempty groups, and
the two vectors of a sum or a product of the same length. -/
def GOp.fits (bs : Array (Array Rat × Array Rat)) : GOp → Bool
  | .add a b | .mul a b => (nodeB bs a).1.size == (nodeB bs b).1.size
  | .maxpool _ groups => groups.all (·.size > 0)
  | _ => true

/-- The conditions of an operation: those on the sizes (`GOp.fits`; a leaky slope may be any
fraction), and an interval that leaves out 0 for each reciprocal. -/
def GOp.ok (bs : Array (Array Rat × Array Rat)) : GOp → Bool
  | .affine _ _ _ => true
  | .relu _ => true
  | .leaky _ _ => true
  | .add a b | .mul a b => (nodeB bs a).1.size == (nodeB bs b).1.size
  | .maxpool _ groups => groups.all (·.size > 0)
  | .sigmoid _ | .tanh _ | .softmax _ | .softrows _ _ | .square _ | .exp _ | .sin _ | .cos _ => true
  | .recip s => let (l, u) := nodeB bs s; (Array.zipWith noZero l u).all id

/-- The box of an operation's output, from the boxes of the nodes before it. -/
def GOp.box (bs : Array (Array Rat × Array Rat)) : GOp → Array Rat × Array Rat
  | .affine s rows b =>
    let (l, u) := nodeB bs s
    (Array.zipWith (fun row bi => bi + sdotLo row l u) rows b,
      Array.zipWith (fun row bi => bi + sdotHi row l u) rows b)
  | .relu s => let (l, u) := nodeB bs s; (l.map (max 0), u.map (max 0))
  | .leaky s a =>
    let (l, u) := nodeB bs s
    (Array.zipWith (leakyLo a) l u, Array.zipWith (leakyHi a) l u)
  | .add a b =>
    let (la, ua) := nodeB bs a
    let (lb, ub) := nodeB bs b
    (Array.zipWith (· + ·) la lb, Array.zipWith (· + ·) ua ub)
  | .maxpool s groups => let (l, u) := nodeB bs s; (groups.map (gmax l), groups.map (gmax u))
  | .sigmoid s => let (l, u) := nodeB bs s; (l.map sigLo, u.map sigHi)
  | .tanh s =>
    let (l, u) := nodeB bs s
    (l.map fun a => 2 * sigLo (2 * a) - 1, u.map fun b => 2 * sigHi (2 * b) - 1)
  | .softmax s => let (l, u) := nodeB bs s; (softLo l u, softHi l u)
  | .softrows s n =>
    let (l, u) := nodeB bs s
    (ofRows n l.size fun k => softLo (rowAt n l k) (rowAt n u k),
      ofRows n l.size fun k => softHi (rowAt n l k) (rowAt n u k))
  | .mul a b =>
    let (la, ua) := nodeB bs a
    let (lb, ub) := nodeB bs b
    let n := min la.size lb.size
    ((Array.range n).map fun j => imulLo (at0 la j) (at0 ua j) (at0 lb j) (at0 ub j),
      (Array.range n).map fun j => imulHi (at0 la j) (at0 ua j) (at0 lb j) (at0 ub j))
  | .square s =>
    let (l, u) := nodeB bs s
    (Array.zipWith sqLo l u, Array.zipWith sqHi l u)
  | .exp s => let (l, u) := nodeB bs s; (l.map expDn, u.map expUp)
  | .recip s => let (l, u) := nodeB bs s; (u.map (1 / ·), l.map (1 / ·))
  | .sin s =>
    let (l, u) := nodeB bs s
    (Array.zipWith TrigLine.sinLow l u, Array.zipWith TrigLine.sinHigh l u)
  | .cos s =>
    let (l, u) := nodeB bs s
    (Array.zipWith TrigLine.cosLow l u, Array.zipWith TrigLine.cosHigh l u)

/-- Interval propagation through the graph: whether every operation met its conditions, and the
boxes of all the nodes. -/
def gBoxes (ops : List GOp) (l u : Array Rat) : Bool × Array (Array Rat × Array Rat) :=
  ops.foldl (fun (r : Bool × Array (Array Rat × Array Rat)) op =>
    (r.1 && op.ok r.2, r.2.push (op.box r.2))) (true, #[(l, u)])

/-- The box of the output of a network graph over the input box `[l, u]`, and whether every
operation met its conditions. -/
def gBounds (ops : List GOp) (l u : Array Rat) : Bool × Array Rat × Array Rat :=
  let r := gBoxes ops l u
  (r.1, (nodeB r.2 ops.length).1, (nodeB r.2 ops.length).2)

end NeuralNet

end Englib
