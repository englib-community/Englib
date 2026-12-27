/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.NeuralNet.GraphFast.Defs

/-!
# A plant steered by a neural network: definitions

The definitions of `Englib.Control.NeuralLoop` (see there for what they mean), without its theorems,
so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `400705`
-/

@[expose] public section

namespace Englib

namespace Control

namespace NeuralLoop

open NeuralNet

/-- Entry `(i, j)` of a matrix given by its rows, 0 outside it. -/
def ent (M : Array (Array Rat)) (i j : Nat) : Rat := at0 (M.getD i #[]) j

/-- Entry `(i, j)` of the product of two matrices, over `n` inner indices. -/
def mulE (n : Nat) (M : Nat → Nat → Rat) (N : Nat → Nat → Rat) (i j : Nat) : Rat :=
  rsum n fun k => M i k * N k j

/-- **What a neural network steers**, all but the plant: the command is `u = net(x + e)`, applied as
`u + v`, and a disturbance `w` acts on the state; `w`, `v` and the error `e` of the measured state
are bounded. The regions of the state are boxes in the coordinates `z`, with `x = T z`. -/
structure Frame where
  /-- The number of states. -/
  n : Nat
  /-- The number of commands. -/
  m : Nat
  /-- The coordinates of the regions, `n × n`. -/
  T : Array (Array Rat)
  /-- Their inverse. -/
  Ti : Array (Array Rat)
  /-- The operations of the controller, node 0 being the measured state. -/
  net : Array GOp
  /-- `|w_i| ≤ W_i`. -/
  W : Array Rat
  /-- `|v_j| ≤ V_j`. -/
  V : Array Rat
  /-- `|e_i| ≤ E_i`. -/
  E : Array Rat

/-- **The loop with a linear plant**: `x⁺ = A x + B (u + v) + w + c`. For the plants given by a
formula, see `Englib.Control.NeuralLoop.Plant` and `Englib.Control.NeuralLoop.Flow`. -/
structure Loop extends Frame where
  /-- The state matrix, `n × n`. -/
  A : Array (Array Rat)
  /-- The input matrix, `n × m`. -/
  B : Array (Array Rat)
  /-- The constant term. -/
  c : Array Rat

/-- A loop is a frame with a linear plant. -/
instance : Coe Loop Frame := ⟨Loop.toFrame⟩

/-- An operation that reads the nodes one further. -/
def shift : GOp → GOp
  | .affine s rows b => .affine (s + 1) rows b
  | .relu s => .relu (s + 1)
  | .leaky s a => .leaky (s + 1) a
  | .add a b => .add (a + 1) (b + 1)
  | .maxpool s g => .maxpool (s + 1) g
  | .sigmoid s => .sigmoid (s + 1)
  | .tanh s => .tanh (s + 1)
  | .softmax s => .softmax (s + 1)
  | .softrows s n => .softrows (s + 1) n
  | .mul a b => .mul (a + 1) (b + 1)
  | .square s => .square (s + 1)
  | .exp s => .exp (s + 1)
  | .recip s => .recip (s + 1)
  | .sin s => .sin (s + 1)
  | .cos s => .cos (s + 1)

/-- A row of `k` entries, from entry `o` of the vector that it reads. -/
def rowOf (o k : Nat) (f : Nat → Rat) : List (Nat × Rat) := (List.range k).map fun j => (o + j, f j)

/-- The measured state, from the vector `(z, w, v, e)`: `T z + e`. -/
def measured (L : Loop) : GOp :=
  .affine 0 ((Array.range L.n).map fun i =>
    (rowOf 0 L.n (ent L.T i) ++ [(L.n + L.n + L.m + i, 1)]).toArray) (Array.replicate L.n 0)

/-- What the state, the disturbance and the error of the command give, in the coordinates of the
regions: `T⁻¹ (A T z + w + B v + c)`. -/
def plant (L : Loop) : GOp :=
  .affine 0 ((Array.range L.n).map fun i =>
    (rowOf 0 L.n (mulE L.n (ent L.Ti) (mulE L.n (ent L.A) (ent L.T)) i) ++
      rowOf L.n L.n (ent L.Ti i) ++
      rowOf (L.n + L.n) L.m (mulE L.n (ent L.Ti) (ent L.B) i)).toArray)
    ((Array.range L.n).map fun i => rsum L.n fun k => ent L.Ti i k * at0 L.c k)

/-- What the command gives, read from node `s`: `T⁻¹ B u`. -/
def command (L : Loop) (s : Nat) : GOp :=
  .affine s ((Array.range L.n).map fun i =>
    (rowOf 0 L.m (mulE L.n (ent L.Ti) (ent L.B) i)).toArray) (Array.replicate L.n 0)

/-- **The loop as one network graph**, from `(z, w, v, e)` to the next `z`. -/
def ops (L : Loop) : Array GOp :=
  let k := L.net.size
  (#[measured L] ++ L.net.map shift) ++ #[plant L, command L (k + 1), .add (k + 2) (k + 3)]

/-- `T T⁻¹` is the identity. -/
def inverseOk (L : Frame) : Bool :=
  (List.range L.n).all fun i => (List.range L.n).all fun j =>
    decide (mulE L.n (ent L.T) (ent L.Ti) i j = if i = j then 1 else 0)

/-- A region: the lower and the upper ends of a box in the coordinates `z`. -/
abbrev Region := Array Rat × Array Rat

/-- The claims `lo i ≤ y_i ≤ hi i` on an output `y` of `n` entries: claim `2 i` for the upper end,
claim `2 i + 1` for the lower one. -/
def within (n : Nat) (lo hi : Nat → Rat) : List (List Rat × Rat) :=
  (List.range n).flatMap fun i =>
    let unit (s : Rat) := (List.range n).map fun j => if j = i then s else 0
    [(unit 1, hi i), (unit (-1), -lo i)]

/-- What a step must show: from the region `S`, the next state is in the region `S'`. -/
def query (L : Loop) (S S' : Region) : GraphProof.Query where
  ops := ops L
  lo := ((Array.range L.n).map (at0 S.1)) ++ (Array.range L.n).map (fun i => -at0 L.W i) ++
    (Array.range L.m).map (fun j => -at0 L.V j) ++ (Array.range L.n).map fun i => -at0 L.E i
  hi := ((Array.range L.n).map (at0 S.2)) ++ (Array.range L.n).map (at0 L.W) ++
    (Array.range L.m).map (at0 L.V) ++ (Array.range L.n).map (at0 L.E)
  claims := within L.n (at0 S'.1) (at0 S'.2)

/-- A limit `a · x ≤ b` holds in a region. -/
def limitOk (L : Frame) (S : Region) (l : Array Rat × Rat) : Bool :=
  decide (rsum L.n (fun j =>
    let g := rsum L.n fun i => at0 l.1 i * ent L.T i j
    if 0 ≤ g then g * at0 S.2 j else g * at0 S.1 j) ≤ l.2)

/-- The steps of a chain of regions: each to the next one, and the last one to itself. -/
def steps {α : Type} : List α → List (α × α)
  | [] => []
  | [S] => [(S, S)]
  | S :: S' :: Ss => (S, S') :: steps (S' :: Ss)

/-- **The check**: the coordinates have an inverse, there is a region and a proof for each step,
every proof passes, and every region meets every limit. -/
def check (L : Loop) (Ss : List Region) (limits : List (Array Rat × Rat))
    (ts : List GraphProof.Tree) : Bool :=
  inverseOk L && !Ss.isEmpty && (steps Ss).length == ts.length &&
    ((steps Ss).zip ts).all (fun p => GraphFast.check (query L p.1.1 p.1.2) p.2) &&
    Ss.all fun S => limits.all (limitOk L S)

end NeuralLoop

end Control

end Englib
