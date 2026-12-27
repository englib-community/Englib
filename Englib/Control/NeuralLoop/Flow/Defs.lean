/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Control.NeuralLoop.Plant.Defs

/-!
# A plant that moves all the time, steered by a neural network: definitions

The definitions of `Englib.Control.NeuralLoop.Flow` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `400705`
-/

@[expose] public section

namespace Englib

namespace Control

namespace NeuralLoop

open NeuralNet

/-- **A loop whose plant is a differential equation** `x' = f(x, u + v) + w(t)`, sampled at each
`period`: the command is computed from the state measured at the start of the period, and held. -/
structure Flow extends Plant where
  /-- The time between two samples. -/
  period : Rat

/-- What a certificate says of one period: the state starts in `start`, moves by at most `drift` (in
the coordinates of the regions) before the next sample, and is in `during` all along. -/
structure Stage where
  /-- The region at the start of the period. -/
  start : Region
  /-- A box around 0 that holds the change of the coordinates since the start of the period. -/
  drift : Region
  /-- A region that holds the state during the whole period. -/
  during : Region
  deriving Inhabited

namespace Flow

/-- The node of the plant's input during the period. -/
def laterAt (L : Flow) : Nat := L.outputAt + 2

/-- From `(z, v, e, d, w)` to the plant's output at the state `T (z + d)`, with the command of the
state `T z`. -/
def middle (L : Flow) : List GOp :=
  L.front ++
    ([Plant.linear 0 (L.rows
        (fun i => rowOf 0 L.n (ent L.T i) ++ rowOf (L.n + L.m + L.n) L.n (ent L.T i))
        fun j => [(L.n + j, 1)]),
      .add (L.outputAt + 1) (L.net.size + 3)] ++
      place L.laterAt (L.laterAt + 1) L.f.toList)

/-- The speed of the plant's input during the period: `(f(x, u + v) + w, 0)`. -/
def speed (L : Flow) : List GOp :=
  let k := L.laterAt + L.f.size
  [Plant.linear k (L.rows (fun i => [(i, 1)]) fun _ => []),
    Plant.linear 0 (L.rows (fun i => [(L.n + L.m + L.n + L.n + i, 1)]) fun _ => []),
    .add (k + 1) (k + 2)]

/-- The operations that give how fast the plant's output changes during the period, the node of
their result and the next node. -/
def slopes (L : Flow) : List GOp × Nat × Nat :=
  let k := L.laterAt + L.f.size + 3
  Tangent.go L.laterAt L.f.toList 0 (k + 1) #[k] #[L.n + L.m]

/-- Three blocks of `n` rows, one for each group of claims. -/
def three (L : Flow) (a b c : Nat → List (Nat × Rat)) : List (List (Nat × Rat)) :=
  (List.range L.n).map a ++ (List.range L.n).map b ++ (List.range L.n).map c

/-- **A period of the loop as one graph**, from `(z, v, e, d, w)`: with `F₀` the plant's output at
the start, `F` the one at `T (z + d)` and `F'` how fast that one changes, it gives `h T⁻¹ F`,
`z + h T⁻¹ F₀` and `z + h T⁻¹ F₀ + h² / 2 T⁻¹ F'`. -/
def ops (L : Flow) : List GOp :=
  let h := L.period
  let none : Nat → List (Nat × Rat) := fun _ => []
  let times (a : Rat) (i : Nat) := rowOf 0 L.n fun k => a * ent L.Ti i k
  let k := L.slopes.2.2
  L.middle ++ (L.speed ++ (L.slopes.1 ++
    [Plant.linear 0 (L.three none (fun i => [(i, 1)]) fun i => [(i, 1)]),
      Plant.linear L.outputAt (L.three none (times h) (times h)),
      Plant.linear (L.laterAt + L.f.size) (L.three (times h) none none),
      Plant.linear L.slopes.2.1 (L.three none none (times (h * h / 2))),
      .add k (k + 1), .add (k + 2) (k + 3), .add (k + 4) (k + 5)]))

/-- The ends of the inputs `(z, v, e, d, w)`: lower, then upper. -/
def box (L : Flow) (S : Stage) : Region :=
  (L.low S.start ++ (Array.range L.n).map (at0 S.drift.1) ++
      (Array.range L.n).map (fun i => -at0 L.W i),
    L.high S.start ++ (Array.range L.n).map (at0 S.drift.2) ++ (Array.range L.n).map (at0 L.W))

/-- What a period must show, with room for the disturbance: the drift stays in its box, the Euler
step `z + h T⁻¹ F₀` is in the region `during`, and the next sample is in the region `S'`. -/
def query (L : Flow) (S : Stage) (S' : Region) : GraphProof.Query where
  ops := L.ops.toArray
  lo := (L.box S).1
  hi := (L.box S).2
  claims :=
    let ends (R : Region → Array Rat) (i : Nat) : Rat :=
      if i < L.n then at0 (R S.drift) i
      else if i < 2 * L.n then at0 (R S.during) (i - L.n) else at0 (R S') (i - 2 * L.n)
    let room (i : Nat) : Rat := L.period * L.push (i % L.n)
    within (3 * L.n) (fun i => ends (·.1) i + room i) fun i => ends (·.2) i - room i

/-- Whether no reciprocal of the plant can be that of 0 during the period. -/
def recipOk (L : Flow) (S : Stage) : Bool :=
  (L.f.all fun | .recip _ => false | _ => true) ||
    (let r := gBoxes (L.middle.take L.laterAt) (L.box S).1 (L.box S).2
    let b := nodeB r.2 L.laterAt
    r.1 && (gBoxes L.f.toList b.1 b.2).1)

/-- Whether the region `R` is inside `R'`. -/
def inside (L : Flow) (R R' : Region) : Bool :=
  (List.range L.n).all fun i => decide (at0 R'.1 i ≤ at0 R.1 i) && decide (at0 R.2 i ≤ at0 R'.2 i)

/-- The conditions on the boxes of a period that goes to the region `S'`: the drift holds 0 inside,
and the region `during` holds the two regions of the samples. -/
def stageOk (L : Flow) (S : Stage) (S' : Region) : Bool :=
  ((List.range L.n).all fun i =>
    decide (at0 S.drift.1 i < 0) && decide (0 < at0 S.drift.2 i)) &&
    L.inside S.start S.during && L.inside S' S.during

/-- **The check** for a plant that is a differential equation. -/
def check (L : Flow) (Ss : List Stage) (limits : List (Array Rat × Rat))
    (ts : List GraphProof.Tree) : Bool :=
  inverseOk L.toFrame && decide (0 < L.period) && Tangent.smooth L.f &&
    (List.range L.n).all (fun i => decide (0 ≤ at0 L.W i)) &&
    !Ss.isEmpty && (steps Ss).length == ts.length &&
    ((steps Ss).zip ts).all (fun p =>
      L.stageOk p.1.1 p.1.2.start && GraphFast.check (L.query p.1.1 p.1.2.start) p.2) &&
    Ss.all fun S => L.recipOk S && limits.all (limitOk L.toFrame S.during)

end Flow

end NeuralLoop

end Control

end Englib
