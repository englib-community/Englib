/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.FlowNetwork.Defs

/-!
# Evacuation of a building as a flow over time: definitions

The definitions of `Englib.Civil.Evacuation` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `400507`
-/

@[expose] public section

namespace Englib

namespace Evacuation

/-- A building as a network: spaces (rooms, corridors, stair landings, exits) joined by one-way
links (doors, corridor and stair sections), in steps of time of a fixed length.

* `cap j`: the most people that may enter link `j` in one step (from the link's width and the
  specific flow of a cited code, or a project choice);
* `delay j`: the steps needed to go through link `j` (at least 1);
* `hold i`: the most people that space `i` may hold (`none`: no limit);
* `exit i`: space `i` is a place of safety (people who reach it stay there);
* `init i`: the people in space `i` at the start.

People are a fluid here: flows may be fractions of a person. Walking speeds, capacities and the
time step are inputs; the model knows nothing of smoke, behaviour or pre-movement time. -/
structure Building (n : Nat) where
  /-- The links, each from its `u` to its `v`. -/
  graph : FinGraph n
  /-- Most people entering each link in one step. -/
  cap : Fin graph.numEdges → Rat
  /-- Steps to go through each link. -/
  delay : Fin graph.numEdges → Nat
  /-- Most people each space may hold (`none`: no limit). -/
  hold : Fin n → Option Rat
  /-- Places of safety. -/
  exit : Fin n → Bool
  /-- People in each space at the start. -/
  init : Fin n → Rat

namespace Building

variable {n : Nat} (B : Building n)

/-- A schedule: `f t j` people enter link `j` during step `t` (from time `t` to `t + 1`). -/
abbrev Schedule (B : Building n) := Nat → Fin B.graph.numEdges → Rat

variable {B}

/-- The people who come out of link `j` at the end of step `t` (they entered it at step
`t + 1 - delay j`; none before the start). -/
def arriving (f : Schedule B) (t : Nat) (j : Fin B.graph.numEdges) : Rat :=
  if B.delay j ≤ t + 1 then f (t + 1 - B.delay j) j else 0

variable (B)

/-- What link `j` takes from space `i`: `d j` when it leaves `i`, minus `a j` when it enters
`i`. -/
def moveQ (d a : Fin B.graph.numEdges → Rat) (j : Fin B.graph.numEdges) (i : Fin n) : Rat :=
  (if (B.graph.edge j).u = i then d j else 0) - (if (B.graph.edge j).v = i then a j else 0)

/-- What all the links take from space `i`: people leaving `d`, people arriving `a`. -/
def netMoveQ (d a : Fin B.graph.numEdges → Rat) (i : Fin n) : Rat :=
  (List.ofFn fun j => B.moveQ d a j i).sum

/-- The people leaving space `i` during step `t`. -/
def leaving (f : Schedule B) (t : Nat) (i : Fin n) : Rat :=
  B.netMoveQ (f t) (fun _ => 0) i

/-- The people in space `i` at time `t`: those at the start, minus those who left, plus those
who arrived. -/
def occ (f : Schedule B) : Nat → Fin n → Rat
  | 0, i => B.init i
  | t + 1, i => occ f t i - B.netMoveQ (f t) (arriving f t) i

/-- Space `i` may hold `x` people: it is a place of safety, has no limit, or `x` is within its
limit. -/
def holdsB (i : Fin n) (x : Rat) : Bool :=
  B.exit i || match B.hold i with
    | some h => decide (x ≤ h)
    | none => true

/-- **Everyone reaches a place of safety by step `T`** under the schedule `f`:

* every link takes at least one step, and the people at the start are not negative;
* at each step, the flow into each link is between 0 and its capacity, and nobody enters a
  link that they could not leave by time `T`;
* nobody leaves a space who is not in it at the start of the step;
* no space holds more than its limit, at any time up to `T`;
* at time `T`, only places of safety have people in them.

These are claims about the network and the schedule given: that the capacities, delays and
limits fit the building is the code's (cited by issuer, edition and clause) or the designer's. -/
structure Evacuates (f : Schedule B) (T : Nat) : Prop where
  /-- Every link takes at least one step. -/
  delay_pos : ∀ j, 1 ≤ B.delay j
  /-- Nobody counted as negative at the start. -/
  init_nonneg : ∀ i, 0 ≤ B.init i
  /-- Flows are not negative. -/
  flow_nonneg : ∀ t < T, ∀ j, 0 ≤ f t j
  /-- Flows are within the capacities. -/
  flow_le : ∀ t < T, ∀ j, f t j ≤ B.cap j
  /-- Nobody is still inside a link at time `T`. -/
  in_time : ∀ t < T, ∀ j, T < t + B.delay j → f t j = 0
  /-- Only people present leave a space. -/
  present : ∀ t < T, ∀ i, B.leaving f t i ≤ B.occ f t i
  /-- No space over its limit. -/
  holds : ∀ t ≤ T, ∀ i, B.holdsB i (B.occ f t i) = true
  /-- At the end, only places of safety are occupied. -/
  cleared : ∀ i, B.exit i = false → B.occ f T i = 0

/-! ### The check, linear in the steps times the size of the building -/

/-- One link added to the running totals: `d j` taken from its `u`, `a j` given to its `v`
(`A[i]` grows by `moveQ d a j i`). The links are read from the array `E`. -/
def addMoveQ (E : Array (Edge n)) (d a : Fin B.graph.numEdges → Rat) (A : Array Rat)
    (j : Fin B.graph.numEdges) : Array Rat :=
  match E[j.val]? with
  | some e => (A.modify e.u (· + d j)).modify e.v (· - a j)
  | none => A

/-- `netMoveQ d a` at every space, in one pass over the links. -/
def netMoveArr (d a : Fin B.graph.numEdges → Rat) : Array Rat :=
  (List.finRange B.graph.numEdges).foldl (B.addMoveQ B.graph.edges.toArray d a)
    (Array.replicate n 0)

/-- The occupancies after a step: `A[i] - N[i]` for each space. -/
def nextArr (A N : Array Rat) : Array Rat :=
  ((List.finRange n).map fun i => A[i.val]?.getD 0 - N[i.val]?.getD 0).toArray

/-- The checks of step `k` from the occupancies `A`: flows within capacity and in time, nobody
leaving who is not there, no space over its limit at the end of the step. -/
def stepOkB (f : Schedule B) (T k : Nat) (A N D : Array Rat) : Bool :=
  let X := nextArr (n := n) A N
  (List.finRange B.graph.numEdges).all (fun j =>
    decide (0 ≤ f k j) && decide (f k j ≤ B.cap j)
      && (!decide (T < k + B.delay j) || f k j == 0))
  && (List.finRange n).all (fun i => decide (D[i.val]?.getD 0 ≤ A[i.val]?.getD 0))
  && (List.finRange n).all (fun i => B.holdsB i (X[i.val]?.getD 0))

/-- Step `k` of the check: from the occupancies at time `k` (`none`: already failed) to those at
time `k + 1`. -/
def stepO (f : Schedule B) (T k : Nat) : Option (Array Rat) → Option (Array Rat)
  | none => none
  | some A =>
    let N := B.netMoveArr (f k) (arriving f k)
    let D := B.netMoveArr (f k) (fun _ => 0)
    if B.stepOkB f T k A N D then some (nextArr (n := n) A N) else none

/-- The occupancies at the start, as an array. -/
def initArr : Array Rat := ((List.finRange n).map B.init).toArray

/-- The first `k` steps of the check, one after the other. -/
def runO (f : Schedule B) (T k : Nat) : Option (Array Rat) :=
  (List.range k).foldl (fun o t => B.stepO f T t o) (some B.initArr)

/-- **The evacuation check**: delays and the start, then `T` steps, then only places of safety
occupied. Linear in `T` times the number of spaces and links (`evacuates_of_evacBQ`). -/
def evacBQ (f : Schedule B) (T : Nat) : Bool :=
  (List.finRange B.graph.numEdges).all (fun j => decide (1 ≤ B.delay j))
  && (List.finRange n).all (fun i => decide (0 ≤ B.init i) && B.holdsB i (B.init i))
  && match B.runO f T T with
    | some A => (List.finRange n).all fun i => B.exit i || A[i.val]?.getD 0 == 0
    | none => false

end Building

end Evacuation

end Englib
