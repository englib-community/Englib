/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.NeuralNet.Graph.Defs

/-!
# Graphs inside graphs, and the slope of a graph along a motion: definitions

The definitions of `Englib.Core.NeuralNet.Tangent` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace NeuralNet

/-- An operation that reads node `f i` in place of node `i`. -/
def GOp.rename (f : Nat → Nat) : GOp → GOp
  | .affine s rows b => .affine (f s) rows b
  | .relu s => .relu (f s)
  | .leaky s a => .leaky (f s) a
  | .add a b => .add (f a) (f b)
  | .maxpool s g => .maxpool (f s) g
  | .sigmoid s => .sigmoid (f s)
  | .tanh s => .tanh (f s)
  | .softmax s => .softmax (f s)
  | .softrows s n => .softrows (f s) n
  | .mul a b => .mul (f a) (f b)
  | .square s => .square (f s)
  | .exp s => .exp (f s)
  | .recip s => .recip (f s)
  | .sin s => .sin (f s)
  | .cos s => .cos (f s)

/-- Where node `i` of a graph goes when its input is node `s` of a larger graph, and its operations
come after the first `base` nodes of that graph. -/
def placed (s base i : Nat) : Nat := if i = 0 then s else base + i - 1

/-- The operations of a graph inside a larger one (`placed`). -/
def place (s base : Nat) (ops : List GOp) : List GOp := ops.map (GOp.rename (placed s base))

namespace Tangent

/-- Whether the slope of an operation is known here, and it reads only the nodes up to `i`: affine
maps, sums, products, squares, exponentials, reciprocals, sines and cosines. -/
def opOk (i : Nat) (op : GOp) : Bool :=
  (match op with
    | .affine .. | .add .. | .mul .. | .square _ | .exp _ | .recip _ | .sin _ | .cos _ => true
    | _ => false) && (reads op).all (decide <| · ≤ i)

/-- Every operation of the graph passes `opOk`. -/
def smooth (ops : Array GOp) : Bool :=
  (List.range ops.size).all fun i => opOk i (ops.getD i default)

/-- The number of entries of the output of an operation, from those of the nodes before it. -/
def sizeOf (z : Nat → Nat) : GOp → Nat
  | .affine _ rows b => min rows.size b.size
  | .add a b | .mul a b => min (z a) (z b)
  | .square s | .exp s | .recip s | .sin s | .cos s => z s
  | _ => 0

/-- The opposite of node `s`, of `k` entries. -/
def neg (s k : Nat) : GOp :=
  .affine s ((Array.range k).map fun j => #[(j, -1)]) (Array.replicate k 0)

/-- **The slope of one operation**: operations whose last one gives how fast the output changes.
Node `j` of the graph is node `v j` here and the slope of node `j` is node `p j`; the output itself
is node `me`, and the new operations start at node `k`. -/
def one (v p z : Nat → Nat) (me k : Nat) : GOp → List GOp
  | .affine s rows b => [.affine (p s) rows (Array.replicate b.size 0)]
  | .add a b => [.add (p a) (p b)]
  | .mul a b => [.mul (p a) (v b), .mul (v a) (p b), .add k (k + 1)]
  | .square s => [.mul (v s) (p s), .add k k]
  | .exp s => [.mul me (p s)]
  | .recip s => [.square me, .mul k (p s), neg (k + 1) (z s)]
  | .sin s => [.cos (v s), .mul k (p s)]
  | .cos s => [.sin (v s), .mul k (p s), neg (k + 1) (z s)]
  | _ => []

/-- **The slopes of all operations** of a graph, one after the other: from operation `i`, with the
nodes of the graph from node `v` on, the slopes of the first `i + 1` nodes at the nodes `pos`, their
sizes `z`, and the next node `k`. It gives the operations, the node of the last slope and the next
node. -/
def go (v : Nat) : List GOp → Nat → Nat → Array Nat → Array Nat → List GOp × Nat × Nat
  | [], i, k, pos, _ => ([], pos.getD i 0, k)
  | op :: ops, i, k, pos, z =>
    let new := one (v + ·) (pos.getD · 0) (z.getD · 0) (v + (i + 1)) k op
    let r := go v ops (i + 1) (k + new.length) (pos.push (k + new.length - 1))
      (z.push (sizeOf (z.getD · 0) op))
    (new ++ r.1, r.2)

end Tangent

end NeuralNet

end Englib
