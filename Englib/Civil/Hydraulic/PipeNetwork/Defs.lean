/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.FlowNetwork.Defs

/-!
# Water distribution networks: the checks over `Rat`

The data and checks of `Englib.Civil.Hydraulic.PipeNetwork` that the checker runs (see there for
what they mean), over `Rat` and without its theorems, so that the checker runs them without
Mathlib. The model builds its `PipeNetwork` from a `PipeNetworkQ` once the resistances are known
to be positive (`PipeNetworkQ.toNet`), and proves the checks are its own
(`PipeNetworkQ.State.balancedB_eq`).

## Field

ANZSRC 2020 `400513`
-/

@[expose] public section

namespace Englib

/-- A water distribution network over `Rat`: pipes (oriented from `u` to `v`), their resistances
(head loss `r Q |Q|`), the reservoir (fixed-head) nodes and their heads, and the water withdrawn
at each node. The model's `PipeNetwork` once the resistances are positive
(`PipeNetworkQ.toNet`). -/
structure PipeNetworkQ (n : Nat) where
  /-- Pipes; `e = (u, v)` is oriented from `u` to `v`. -/
  graph : FinGraph n
  /-- Resistance of each pipe. -/
  resistance : Fin graph.numEdges → Rat
  /-- Reservoir (fixed-head) nodes; all others are junctions. -/
  reservoir : Fin n → Bool
  /-- Head of each reservoir (ignored at junctions). -/
  reservoirHead : Fin n → Rat
  /-- Water withdrawn at each node. -/
  demand : Fin n → Rat

namespace PipeNetworkQ

variable {n : Nat} (N : PipeNetworkQ n)

/-- A hydraulic state: pipe flows (positive from `u` to `v`) and nodal heads. -/
structure State where
  /-- Flow in each pipe, positive from `u` to `v`. -/
  flow : Fin N.graph.numEdges → Rat
  /-- Hydraulic head at each node. -/
  head : Fin n → Rat

namespace State

variable {N}

/-- The head drop along pipe `j`, reading the pipe from the array `E`. The model's
`State.dropFast`. -/
def dropFast (S : N.State) (E : Array (Edge n)) (j : Fin N.graph.numEdges) : Rat :=
  match E[j.val]? with
  | some e => S.head e.u - S.head e.v
  | none => 0

/-- The balance check (continuity at every junction, reservoir heads as given) as one pass over
the pipes, then one pass over the nodes. The model's `State.balancedB` (`balancedB_eq`). -/
def balancedB (S : N.State) : Bool :=
  let A := N.graph.outflowArrQ S.flow
  (List.finRange n).all fun i =>
    if N.reservoir i then decide (S.head i = N.reservoirHead i)
    else decide (A[i.val]?.getD 0 = -N.demand i)

end State

/-- The number of junctions: the nodes that are not reservoirs. -/
def junctions : Nat := (List.finRange n).countP fun i => !N.reservoir i

/-- **Every junction is linked to a reservoir**, in one pass over the nodes. `feed` gives for each
junction a pipe that joins it to a node of lower `rank`, so that following these pipes ends at a
reservoir. Both come from an untrusted search; `E` holds the pipes. What it proves: `Fed`
(`PipeNetworkQ.fed_of_fedB`). -/
def fedB (E : Array (Edge n)) (rank feed : Array Nat) : Bool :=
  (List.finRange n).all fun i => N.reservoir i ||
    match E[feed.getD i E.size]? with
    | some e =>
      (decide (e.u = i) && decide (rank.getD e.v 0 < rank.getD i 0)) ||
        (decide (e.v = i) && decide (rank.getD e.u 0 < rank.getD i 0))
    | none => false

end PipeNetworkQ

/-- What the pressure must be at the nodes. The pressure head at a node is its hydraulic head
minus its elevation, `H i − z i`: the height of water that the pressure can hold up. Same length
unit as the heads. -/
structure PressureLimits (n : Nat) where
  /-- Elevation of each node, from the same level as the heads. -/
  elevation : Fin n → Rat
  /-- The least pressure head allowed at each node; `none`: no lower limit there. -/
  low : Fin n → Option Rat
  /-- The largest pressure head allowed at each node; `none`: no upper limit there. -/
  high : Fin n → Option Rat

namespace PressureLimits

variable {n : Nat} (P : PressureLimits n)

/-- The node has a limit, low or high. -/
def limited (i : Fin n) : Bool := (P.low i).isSome || (P.high i).isSome

/-- The pressure head at node `i`, for the heads `H`, keeps the limits there with `margin` to
spare. -/
def nodeOk (H : Fin n → Rat) (margin : Rat) (i : Fin n) : Bool :=
  (match P.low i with
    | some p => decide (p + margin ≤ H i - P.elevation i)
    | none => true) &&
  match P.high i with
    | some p => decide (H i - P.elevation i + margin ≤ p)
    | none => true

end PressureLimits

namespace PipeNetworkQ

variable {n : Nat} {N : PipeNetworkQ n}

/-- **The pressure check**: the tolerance is not negative, every junction is linked to a
reservoir, some node has a limit, and every limit is kept with `junctions × tol` to spare. That
margin covers the distance from the certified heads to the exact ones
(`PipeNetwork.SteadyState.head_dist_le`). -/
def State.pressureB (S : N.State) (tol : Rat) (P : PressureLimits n) (rank feed : Array Nat) :
    Bool :=
  let margin := (N.junctions : Rat) * tol
  decide (0 ≤ tol) && N.fedB N.graph.edges.toArray rank feed &&
    (List.finRange n).any P.limited && (List.finRange n).all (P.nodeOk S.head margin)

end PipeNetworkQ

end Englib
