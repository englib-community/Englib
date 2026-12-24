/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.NeuralNet.Defs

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
* `leaky src a`: `x` if `x ≥ 0`, otherwise `a x` (a leaky ReLU, with `a ≥ 0`);
* `add a b`: the sum of two vectors (a residual connection);
* `maxpool src groups`: `y_k = max_{j ∈ groups_k} x_j` (max pooling; each group nonempty). -/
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
  deriving Repr, Inhabited

/-- The entry `j` of a vector, 0 outside it. -/
def at0 (x : Array Rat) (j : Nat) : Rat := x.getD j 0

/-- A sparse row times a vector. -/
def sdot (row : Array (Nat × Rat)) (x : Array Rat) : Rat :=
  row.foldl (fun s p => s + p.2 * at0 x p.1) 0

/-- The least value of a sparse row times a vector of the box `[l, u]`. -/
def sdotLo (row : Array (Nat × Rat)) (l u : Array Rat) : Rat :=
  row.foldl (fun s p => s + (if 0 ≤ p.2 then p.2 * at0 l p.1 else p.2 * at0 u p.1)) 0

/-- The greatest value of a sparse row times a vector of the box `[l, u]`. -/
def sdotHi (row : Array (Nat × Rat)) (l u : Array Rat) : Rat :=
  row.foldl (fun s p => s + (if 0 ≤ p.2 then p.2 * at0 u p.1 else p.2 * at0 l p.1)) 0

/-- The leaky rectified linear unit of slope `a`. -/
def leakyR (a x : Rat) : Rat := if 0 ≤ x then x else a * x

/-- The maximum of a vector over a group of indices (0 for an empty group). -/
def gmax (x : Array Rat) (g : Array Nat) : Rat :=
  match g.toList with
  | [] => 0
  | j :: js => js.foldl (fun m k => max m (at0 x k)) (at0 x j)

/-- The vector of node `i`, the empty vector if there is none. -/
def node (vals : Array (Array Rat)) (i : Nat) : Array Rat := vals.getD i #[]

/-- The output of an operation, from the vectors of the nodes before it. -/
def GOp.eval (vals : Array (Array Rat)) : GOp → Array Rat
  | .affine s rows b => Array.zipWith (fun row bi => bi + sdot row (node vals s)) rows b
  | .relu s => (node vals s).map (max 0)
  | .leaky s a => (node vals s).map (leakyR a)
  | .add a b => Array.zipWith (· + ·) (node vals a) (node vals b)
  | .maxpool s groups => groups.map (gmax (node vals s))

/-- The vectors of all the nodes: the input, then each operation in turn. -/
def gRun (ops : List GOp) (x : Array Rat) : Array (Array Rat) :=
  ops.foldl (fun vals op => vals.push (op.eval vals)) #[x]

/-- The output of a network graph: the vector of its last node. -/
def gEval (ops : List GOp) (x : Array Rat) : Array Rat := node (gRun ops x) ops.length

/-- The box of node `i`, empty if there is none. -/
def nodeB (bs : Array (Array Rat × Array Rat)) (i : Nat) : Array Rat × Array Rat :=
  bs.getD i (#[], #[])

/-- The conditions of an operation: a leaky slope at least 0, nonempty groups, and the two
vectors of a sum of the same length. -/
def GOp.ok (bs : Array (Array Rat × Array Rat)) : GOp → Bool
  | .affine _ _ _ => true
  | .relu _ => true
  | .leaky _ a => decide (0 ≤ a)
  | .add a b => (nodeB bs a).1.size == (nodeB bs b).1.size
  | .maxpool _ groups => groups.all (·.size > 0)

/-- The box of an operation's output, from the boxes of the nodes before it. -/
def GOp.box (bs : Array (Array Rat × Array Rat)) : GOp → Array Rat × Array Rat
  | .affine s rows b =>
    let (l, u) := nodeB bs s
    (Array.zipWith (fun row bi => bi + sdotLo row l u) rows b,
      Array.zipWith (fun row bi => bi + sdotHi row l u) rows b)
  | .relu s => let (l, u) := nodeB bs s; (l.map (max 0), u.map (max 0))
  | .leaky s a => let (l, u) := nodeB bs s; (l.map (leakyR a), u.map (leakyR a))
  | .add a b =>
    let (la, ua) := nodeB bs a
    let (lb, ub) := nodeB bs b
    (Array.zipWith (· + ·) la lb, Array.zipWith (· + ·) ua ub)
  | .maxpool s groups => let (l, u) := nodeB bs s; (groups.map (gmax l), groups.map (gmax u))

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
