/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Control.NeuralLoop.Defs
public import Englib.Core.NeuralNet.Tangent.Defs

/-!
# A nonlinear plant steered by a neural network: definitions

The definitions of `Englib.Control.NeuralLoop.Plant` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `400705`
-/

@[expose] public section

namespace Englib

namespace Control

namespace NeuralLoop

open NeuralNet

/-- **A loop with a plant given by a formula**, written as the operations `f` of a graph: its input
is the state followed by the applied command, and its output has one entry per state. -/
structure Plant extends Frame where
  /-- The operations of the plant, node 0 being `(x, u + v)`. -/
  f : Array GOp

/-- A loop is a frame with a plant. -/
instance : Coe Plant Frame := ⟨Plant.toFrame⟩

namespace Plant

/-- An affine map without constants, given by lists of its rows. -/
def linear (s : Nat) (rows : List (List (Nat × Rat))) : GOp :=
  .affine s (rows.map List.toArray).toArray (Array.replicate rows.length 0)

/-- `n + m` rows: those of the state, then those of the command. -/
def rows (L : Plant) (r : Nat → List (Nat × Rat)) (q : Nat → List (Nat × Rat)) :
    List (List (Nat × Rat)) :=
  (List.range (L.n + L.m)).map fun i => if i < L.n then r i else q (i - L.n)

/-- The node of the plant's input, after the measured state and the controller. -/
def inputAt (L : Plant) : Nat := L.net.size + 4

/-- The node of the plant's output. -/
def outputAt (L : Plant) : Nat := L.inputAt + L.f.size

/-- **From `(z, v, e, …)` to the plant's output**: the measured state `T z + e`, the controller, the
input `(T z, u + v)` of the plant, and the plant. -/
def front (L : Plant) : List GOp :=
  linear 0 ((List.range L.n).map fun i => rowOf 0 L.n (ent L.T i) ++ [(L.n + L.m + i, 1)]) ::
    (place 1 2 L.net.toList ++
      ([linear 0 (L.rows (fun i => rowOf 0 L.n (ent L.T i)) fun j => [(L.n + j, 1)]),
        linear (L.net.size + 1) (L.rows (fun _ => []) fun j => [(j, 1)]),
        .add (L.net.size + 2) (L.net.size + 3)] ++
        place L.inputAt (L.inputAt + 1) L.f.toList))

/-- **A step of the loop as one graph**, from `(z, v, e)` to the next `z`, without the
disturbance. -/
def ops (L : Plant) : List GOp :=
  L.front ++ [linear L.outputAt ((List.range L.n).map fun i => rowOf 0 L.n (ent L.Ti i))]

/-- How much the disturbance moves coordinate `i` at most: `Σ_k |T⁻¹_ik| W_k`. -/
def push (L : Plant) (i : Nat) : Rat :=
  rsum L.n fun k => (let a := ent L.Ti i k; if 0 ≤ a then a else -a) * at0 L.W k

/-- The lower ends of the inputs `(z, v, e)`. -/
def low (L : Plant) (S : Region) : Array Rat :=
  (Array.range L.n).map (at0 S.1) ++ (Array.range L.m).map (fun j => -at0 L.V j) ++
    (Array.range L.n).map fun i => -at0 L.E i

/-- The upper ends of the inputs `(z, v, e)`. -/
def high (L : Plant) (S : Region) : Array Rat :=
  (Array.range L.n).map (at0 S.2) ++ (Array.range L.m).map (at0 L.V) ++
    (Array.range L.n).map (at0 L.E)

/-- What a step must show: from the region `S`, the next state is in the region `S'`, with room for
the disturbance. -/
def query (L : Plant) (S S' : Region) : GraphProof.Query where
  ops := L.ops.toArray
  lo := L.low S
  hi := L.high S
  claims := within L.n (fun i => at0 S'.1 i + L.push i) fun i => at0 S'.2 i - L.push i

/-- **The check**, as `NeuralLoop.check`, for a plant that gives the next state. -/
def check (L : Plant) (Ss : List Region) (limits : List (Array Rat × Rat))
    (ts : List GraphProof.Tree) : Bool :=
  inverseOk L && !Ss.isEmpty && (steps Ss).length == ts.length &&
    ((steps Ss).zip ts).all (fun p => GraphFast.check (L.query p.1.1 p.1.2) p.2) &&
    Ss.all fun S => limits.all (limitOk L S)

end Plant

end NeuralLoop

end Control

end Englib
