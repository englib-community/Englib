/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Finite indexed graphs: definitions

The definitions of `Englib.Core.Graph` (see there for what they mean), without its theorems, so that
the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

/-- An edge between two *distinct* vertices of `Fin n`. -/
structure Edge (n : Nat) where
  /-- First endpoint. -/
  u : Fin n
  /-- Second endpoint. -/
  v : Fin n
  /-- Non-degeneracy: an edge never joins a vertex to itself. -/
  ne : u ≠ v
  deriving DecidableEq, Repr

namespace Edge

variable {n : Nat}

/-- Vertex `i` is an endpoint of edge `e`. -/
def Incident (e : Edge n) (i : Fin n) : Prop := e.u = i ∨ e.v = i

instance (e : Edge n) (i : Fin n) : Decidable (e.Incident i) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- Build an edge from raw indices when the distinctness check succeeds. -/
def mk? (u v : Fin n) : Option (Edge n) :=
  if h : u = v then none else some ⟨u, v, h⟩

end Edge

/-- A finite undirected (multi)graph on vertices `Fin n`. -/
structure FinGraph (n : Nat) where
  /-- The edge list (order irrelevant; repeated edges allowed). -/
  edges : List (Edge n)
  deriving Repr

namespace FinGraph

variable {n : Nat} (g : FinGraph n)

/-- `i` and `j` are adjacent: some edge joins them (in either orientation). -/
def Adj (i j : Fin n) : Prop :=
  ∃ e ∈ g.edges, (e.u = i ∧ e.v = j) ∨ (e.v = i ∧ e.u = j)

/-- Vertex `i` touches at least one edge. -/
def Attached (i : Fin n) : Prop := ∃ e ∈ g.edges, e.Incident i

instance (i : Fin n) : Decidable (g.Attached i) :=
  decidable_of_iff (g.edges.any fun e => decide (e.Incident i)) (by simp [Attached])

/-- Reflexive-transitive closure of adjacency, starting from `s`. -/
inductive Reach (s : Fin n) : Fin n → Prop
  /-- Every vertex reaches itself. -/
  | refl : Reach s s
  /-- Extend a path by one adjacent step. -/
  | tail {i j : Fin n} : Reach s i → g.Adj i j → Reach s j

/-- Every vertex is reachable from `s`. -/
def ConnectedFrom (s : Fin n) : Prop := ∀ v, g.Reach s v

/-- The graph is connected (vacuously true for `n = 0`). -/
def Connected : Prop := ∀ s t : Fin n, g.Reach s t

/-- One relaxation step: mark every vertex adjacent to an already-marked one. -/
def expand (m : Fin n → Bool) : Fin n → Bool := fun v =>
  m v || g.edges.any fun e => (m e.u && decide (e.v = v)) || (m e.v && decide (e.u = v))

/-- `k` rounds of `expand` starting from the singleton `{s}`. -/
def reachClosureAux (s : Fin n) : Nat → Fin n → Bool
  | 0 => fun v => decide (v = s)
  | k + 1 => g.expand (reachClosureAux s k)

/-- Vertices reachable from `s` (`n` rounds always suffice for `n` vertices). -/
def reachClosure (s : Fin n) : Fin n → Bool := g.reachClosureAux s n

/-- Bool checker: every vertex is marked reachable from `s`. -/
def connectedFromB (s : Fin n) : Bool :=
  (List.finRange n).all fun v => g.reachClosure s v

end FinGraph

end Englib
