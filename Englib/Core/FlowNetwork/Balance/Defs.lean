/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Graph
public import Englib.Core.FlowNetwork.Defs

/-!
# Flow diagrams: balance at every node, and a relief path for every vessel: definitions

The definitions of `Englib.Core.FlowNetwork.Balance` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace FlowBalance

/-- A directed path along the lines of `g`, each followed from its `u` to its `v` (the drawn
direction): `Downstream g s v` says that `v` can be reached from `s` going with the arrows. -/
inductive Downstream {n : Nat} (g : FinGraph n) (s : Fin n) : Fin n → Prop
  /-- Every node is downstream of itself. -/
  | refl : Downstream g s s
  /-- Follow one more line, in its drawn direction. -/
  | tail {e : Edge n} : Downstream g s e.u → e ∈ g.edges → Downstream g s e.v

/-- One step of the search: mark every node at the end of a line that starts at a marked node. -/
def dexpand {n : Nat} (g : FinGraph n) (m : Fin n → Bool) : Fin n → Bool := fun v =>
  m v || g.edges.any fun e => m e.u && decide (e.v = v)

/-- `k` steps of the search from `s`. -/
def downAux {n : Nat} (g : FinGraph n) (s : Fin n) : Nat → Fin n → Bool
  | 0 => fun v => decide (v = s)
  | k + 1 => dexpand g (downAux g s k)

/-- The nodes downstream of `s` (`n` steps are enough for `n` nodes). -/
def down {n : Nat} (g : FinGraph n) (s : Fin n) : Fin n → Bool := downAux g s n

end FlowBalance

end Englib

namespace Englib

namespace FlowBalance

/-- A flow diagram: `n` nodes and the lines of `g`, each drawn from `u` to `v`. -/
structure Net where
  /-- Number of nodes. -/
  n : Nat
  /-- The lines, each drawn from its `u` to its `v` (the direction of flow). -/
  g : FinGraph n
  /-- Design flow in each line, from `u` to `v` (kg/s or m³/h: one unit for all). -/
  q : Fin g.numEdges → Rat
  /-- What each node gives to the network: positive for a source, negative for a sink. -/
  s : Fin n → Rat
  /-- Largest flow a line can carry, if given. -/
  cap : Fin g.numEdges → Option Rat
  /-- The line has an isolation valve (one that can be closed). -/
  isolable : Fin g.numEdges → Bool
  /-- The node is a vessel that needs a relief path. -/
  vessel : Fin n → Bool
  /-- The node is a relief device. -/
  relief : Fin n → Bool
  /-- The node is a place where relieved fluid can go (a flare, a vent to air). -/
  disposal : Fin n → Bool
  /-- Relief load of a vessel, from the relief study (0 if none). -/
  load : Fin n → Rat
  /-- Relieving capacity of a relief device (same unit as `load`). -/
  capacity : Fin n → Rat

namespace Net

variable (N : Net)

/-- The lines with no isolation valve: those that cannot be closed. -/
def «open» : FinGraph N.n :=
  ⟨(List.finRange N.g.numEdges).filterMap fun j =>
    if N.isolable j then none else some (N.g.edge j)⟩

/-- From relief device `r`, lines that cannot be closed lead (in their drawn direction) to a
disposal place. -/
def vents (r : Fin N.n) : Bool :=
  N.relief r && (List.finRange N.n).any fun d => N.disposal d && down N.open r d

/-- The relief devices that serve vessel `v`: reached from it, in the drawn direction, by lines
that cannot be closed, and themselves venting. -/
def serves (v r : Fin N.n) : Bool := N.vents r && down N.open v r

variable {N}

/-- Relief capacity available to vessel `v`. Over `Rat`, the model's `available`
(`availableQ_eq`); written by hand. -/
def availableQ (v : Fin N.n) : Rat :=
  (List.ofFn fun r => if N.serves v r = true then N.capacity r else 0).sum

/-- The flow checks, with the fast balance check. The model's `flowOk` (`flowOkQ_eq`); written
by hand. -/
def flowOkQ : Bool :=
  N.g.conservesBQ N.q N.s &&
    (List.finRange N.g.numEdges).all fun j =>
      decide (0 ≤ N.q j) && match N.cap j with
        | some c => decide (N.q j ≤ c)
        | none => true

/-- The relief check. The model's `reliefOk` (`reliefOkQ_eq`); written by hand. -/
def reliefOkQ : Bool :=
  (List.finRange N.n).all fun v =>
    !N.vessel v || ((List.finRange N.n).any (N.serves v) && decide (N.load v ≤ N.availableQ v))

end Net

end FlowBalance

end Englib
