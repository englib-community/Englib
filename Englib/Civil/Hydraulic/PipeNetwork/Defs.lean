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

end PipeNetworkQ

end Englib
