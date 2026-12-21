/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Electrical.Power.DCPowerFlow.Defs

/-!
# Cascading outages of a power grid: definitions

The definitions of `Englib.Electrical.Power.Cascade` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `400805`
-/

@[expose] public section

namespace Englib

namespace DCGrid

variable {n : Nat} {G : DCGrid n Rat}

/-- A stage of a cascade: the lines out of service, the injections (after any load shed or
generation cut), and the bus angles. -/
structure Stage (G : DCGrid n Rat) where
  /-- Lines out of service. -/
  out : Fin G.graph.numEdges → Bool
  /-- Injection at each bus; ignored at the slack. -/
  P : Fin n → Rat
  /-- Bus angles. -/
  S : G.State

namespace Stage

/-- The flow on line `j`, `0` if it is out, reading the line from the array `E`. -/
def flowQ (E : Array (Edge n)) (t : Stage G) (j : Fin G.graph.numEdges) : Rat :=
  if t.out j then 0 else t.S.flowFastQ E j

/-- Line `j` trips at the end of the stage: it is in service and over its limit. -/
def tripsQ (E : Array (Edge n)) (t : Stage G) (j : Fin G.graph.numEdges) : Bool :=
  !t.out j && decide (G.limit j < (t.flowQ E j).abs)

/-- The injections only come down: at every bus but the slack, `P' i` lies between `0` and
the base injection (load shed, generation cut). -/
def reducedB (G : DCGrid n Rat) (P' : Fin n → Rat) : Bool :=
  (List.finRange n).all fun i => decide (i = G.slack) ||
    decide (0 ≤ P' i ∧ P' i ≤ G.injection i) || decide (G.injection i ≤ P' i ∧ P' i ≤ 0)

/-- Power injected at the slack bus: what leaves it through the lines in service. -/
def slackQ (E : Array (Edge n)) (t : Stage G) : Rat :=
  (G.graph.outflowArrQ (t.flowQ E))[G.slack.val]?.getD 0

/-- A stage is a power flow: slack angle `0`, Kirchhoff's law at every other bus with the
lines out removed, injections only reduced, and the slack's injection in `[smin, smax]`. -/
def okBQ (E : Array (Edge n)) (smin smax : Rat) (t : Stage G) : Bool :=
  let sl := t.slackQ E
  decide (t.S.angle G.slack = 0) && G.kclBQ (t.flowQ E) t.P && reducedB G t.P &&
    decide (smin ≤ sl ∧ sl ≤ smax)

/-- The next stage has the lines out of this one and those that trip. -/
def nextB (E : Array (Edge n)) (a b : Stage G) : Bool :=
  (List.finRange G.graph.numEdges).all fun j => b.out j == (a.out j || a.tripsQ E j)

/-- No line trips: every line in service is within its limit. -/
def stableB (E : Array (Edge n)) (t : Stage G) : Bool :=
  (List.finRange G.graph.numEdges).all fun j => !t.tripsQ E j

/-- The load shed: at the buses with a load (negative base injection, not the slack), how much
the injection went up towards `0`. -/
def shedQ (G : DCGrid n Rat) (t : Stage G) : Rat :=
  ((List.finRange n).map fun i =>
    if i ≠ G.slack ∧ G.injection i < 0 then t.P i - G.injection i else 0).sum

end Stage

/-- **The cascade check.** The first stage has the lines `init` out; every stage is a power flow
(`okBQ`); each next stage adds the lines that tripped; the last stage is stable; and the load shed
there is at most `maxShed`. -/
def cascadeBQ (G : DCGrid n Rat) (init : Fin G.graph.numEdges → Bool) (smin smax maxShed : Rat)
    (stages : List (Stage G)) : Bool :=
  let E := G.graph.edges.toArray
  match stages.head?, stages.getLast? with
  | some f, some l =>
    (List.finRange G.graph.numEdges).all (fun j => f.out j == init j) &&
      stages.all (Stage.okBQ E smin smax) &&
      (stages.zip stages.tail).all (fun p => Stage.nextB E p.1 p.2) &&
      Stage.stableB E l && decide (Stage.shedQ G l ≤ maxShed)
  | _, _ => false

end DCGrid

end Englib
