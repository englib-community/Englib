/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Graph

/-!
# Flows on networks: conservation and Tellegen's theorem: definitions

The definitions of `Englib.Core.FlowNetwork` (see there for what they mean), without its theorems,
so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace FinGraph

variable {n : Nat} (g : FinGraph n)

/-- Number of edges. -/
abbrev numEdges : Nat := g.edges.length

/-- The `j`-th edge. -/
abbrev edge (j : Fin g.numEdges) : Edge n := g.edges.get j

variable {g}

variable (g)

/-- The edges `js`, each traversed from its `u` to its `v`, form a directed
walk from `a` to `b`. -/
def IsWalk : Fin n → Fin n → List (Fin g.numEdges) → Prop
  | a, b, [] => a = b
  | a, b, j :: js => (g.edge j).u = a ∧ IsWalk (g.edge j).v b js

instance decIsWalk : ∀ (a b : Fin n) (js : List (Fin g.numEdges)), Decidable (g.IsWalk a b js)
  | a, b, [] => inferInstanceAs (Decidable (a = b))
  | _, b, j :: js =>
    have := decIsWalk (g.edge j).v b js
    inferInstanceAs (Decidable (_ ∧ _))

variable {g}

end FinGraph

end Englib

namespace Englib

namespace FinGraph

variable {n : Nat} (g : FinGraph n)

/-- Net flow leaving vertex `i` through the edges, for edge flows `q`
oriented from `u` to `v`. Over `Rat`, the model's `netOutflow` (`netOutflowQ_eq`). -/
def netOutflowQ (q : Fin g.numEdges → Rat) (i : Fin n) : Rat :=
  (List.ofFn fun j => ((if (g.edge j).u = i then q j else 0) - (if
      (g.edge j).v = i then q j else 0))).sum

/-- The flow `q` conserves the injections `s`: at every vertex, the net
outflow equals the injection (continuity, Kirchhoff's current law).
Over `Rat`, the model's `Conserves` (`ConservesQ_eq`). -/
def ConservesQ (q : Fin g.numEdges → Rat) (s : Fin n → Rat) : Prop :=
  ∀ i, g.netOutflowQ q i = s i

/-- What edge `j` adds to the net outflow of vertex `i`.
Over `Rat`, the model's `contrib` (`contribQ_eq`). -/
def contribQ (q : Fin g.numEdges → Rat) (j : Fin g.numEdges) (i : Fin n) : Rat :=
  (if (g.edge j).u = i then q j else 0) - (if (g.edge j).v = i then q j else 0)

/-- One edge added to the running totals: its flow leaves `u` and enters `v`. The edges are
read from the array `E` (one step each, unlike the list).
Over `Rat`, the model's `addEdge` (`addEdgeQ_eq`). -/
def addEdgeQ (E : Array (Edge n)) (q : Fin g.numEdges → Rat) (A : Array Rat) (j : Fin g.numEdges) :
    Array Rat :=
  match E[j.val]? with
  | some e => (A.modify e.u (· + q j)).modify e.v (· - q j)
  | none => A

/-- **The net outflow of every vertex, in one pass over the edges** (fast on large networks).
Over `Rat`, the model's `outflowArr` (`outflowArrQ_eq`). -/
def outflowArrQ (q : Fin g.numEdges → Rat) : Array Rat :=
  let E := g.edges.toArray
  (List.finRange g.numEdges).foldl (fun A j => g.addEdgeQ E q A j) (Array.replicate n 0)

/-- The balance check as one pass over the edges, then one pass over the vertices (fast on
large networks). Over `Rat`, the model's `conservesB` (`conservesBQ_eq`). -/
def conservesBQ (q : Fin g.numEdges → Rat) (s : Fin n → Rat) : Bool :=
  let A := g.outflowArrQ q
  (List.finRange n).all fun i => decide (A[i.val]?.getD 0 = s i)

variable {g}

variable (g)

variable {g}

end FinGraph

end Englib
