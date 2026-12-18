/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.FlowNetwork.Defs
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Ring
public import Englib.Core.Graph
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Flows on networks: conservation and Tellegen's theorem

Many engineering networks carry a conserved quantity along their edges:
water in pipe networks, current in electrical circuits and power grids, heat
in thermal networks. Orient every edge `e = (u, v)` from `u` to `v` and let
`q e` be its flow (negative when it runs from `v` to `u`). The **net outflow**
at a vertex is what leaves it through the edges; a flow **conserves** the
injections `s` when the net outflow at every vertex equals its injection
(positive for a source, negative for a sink). This is Kirchhoff's current law
or the continuity equation.

## Main definitions

* `FinGraph.numEdges`, `FinGraph.edge`: edges indexed by `Fin m`.
* `FinGraph.netOutflow q i`: flow leaving vertex `i`.
* `FinGraph.Conserves q s`: continuity at every vertex (decidable).
* `FinGraph.IsWalk a b js`: the edges `js`, traversed from `u` to `v`, form a
  directed walk from `a` to `b` (decidable).

## Main statements

* `FinGraph.sum_netOutflow`: the net outflows sum to zero.
* `FinGraph.Conserves.sum_eq_zero`: **global balance**, total injection is
  zero (sources supply exactly what sinks take).
* `FinGraph.IsWalk.conserves`: the edge counts of a directed walk from `a`
  to `b` are a flow conserving a unit injection at `a` and withdrawal at `b`;
  hence potentials telescope along it (`FinGraph.IsWalk.telescope`), and if
  every edge cost is at most the potential drop along it, the cost of the
  walk is at most `π a − π b` (`FinGraph.IsWalk.cost_le`): the weak-duality
  argument behind flow-based bounds such as implicit path enumeration (IPET)
  in worst-case execution time analysis.
* `FinGraph.sum_mul_netOutflow`, `FinGraph.Conserves.tellegen`:
  **Tellegen's theorem**, for any potentials `p` (heads, voltages,
  temperatures), `Σₑ q e · (p u − p v) = Σᵢ p i · s i`: the power
  transported by the edges equals the power injected at the vertices.

## Implementation notes

Everything holds over any commutative ring and is purely algebraic: no
constitutive law (head loss, Ohm's law) is assumed, so these results apply
to every network model built on them, including approximate solutions.

## References

* [B. D. H. Tellegen, *A general network theorem, with applications*][tellegen1952]

## Tags

network, flow, conservation, Kirchhoff's current law, continuity, Tellegen

## Summary

- Contents: flows on graphs, continuity (Kirchhoff's current law), directed walks
- Results: **global balance**, **Tellegen's theorem** (any commutative ring), walks are unit flows,
  **weak duality along walks**
-/

@[expose] public section

open Finset

namespace Englib

namespace FinGraph

variable {n : ℕ} (g : FinGraph n) {R : Type} [CommRing R]

/-- Net flow leaving vertex `i` through the edges, for edge flows `q`
oriented from `u` to `v`. -/
def netOutflow (q : Fin g.numEdges → R) (i : Fin n) : R :=
  ∑ j, ((if (g.edge j).u = i then q j else 0) - (if (g.edge j).v = i then q j else 0))

/-- The checker's `netOutflowQ` (over `ℚ`, in `Defs`) is `netOutflow`. -/
theorem netOutflowQ_eq (q : Fin g.numEdges → ℚ) (i : Fin n) :
    netOutflowQ g q i = netOutflow g q i := by simp only [netOutflowQ, netOutflow, Fin.sum_ofFn]

/-- The flow `q` conserves the injections `s`: at every vertex, the net
outflow equals the injection (continuity, Kirchhoff's current law). -/
def Conserves (q : Fin g.numEdges → R) (s : Fin n → R) : Prop :=
  ∀ i, g.netOutflow q i = s i

/-- The checker's `ConservesQ` (over `ℚ`, in `Defs`) is `Conserves`. -/
theorem ConservesQ_eq (q : Fin g.numEdges → ℚ) (s : Fin n → ℚ) :
    ConservesQ g q s = Conserves g q s :=
  by simp only [ConservesQ, Conserves, Englib.FinGraph.netOutflowQ_eq]

/-- What edge `j` adds to the net outflow of vertex `i`. -/
def contrib (q : Fin g.numEdges → R) (j : Fin g.numEdges) (i : Fin n) : R :=
  (if (g.edge j).u = i then q j else 0) - (if (g.edge j).v = i then q j else 0)

/-- The checker's `contribQ` (over `ℚ`, in `Defs`) is `contrib`. -/
theorem contribQ_eq (q : Fin g.numEdges → ℚ) (j : Fin g.numEdges) (i : Fin n) :
    contribQ g q j i = contrib g q j i := rfl

/-- One edge added to the running totals: its flow leaves `u` and enters `v`. The edges are
read from the array `E` (one step each, unlike the list). -/
def addEdge (E : Array (Edge n)) (q : Fin g.numEdges → R) (A : Array R) (j : Fin g.numEdges) :
    Array R :=
  match E[j.val]? with
  | some e => (A.modify e.u (· + q j)).modify e.v (· - q j)
  | none => A

/-- The checker's `addEdgeQ` (over `ℚ`, in `Defs`) is `addEdge`. -/
theorem addEdgeQ_eq (E : Array (Edge n)) (q : Fin g.numEdges → ℚ) (A : Array ℚ)
    (j : Fin g.numEdges) :
    addEdgeQ g E q A j = addEdge g E q A j := rfl

/-- **The net outflow of every vertex, in one pass over the edges** (fast on large networks). -/
def outflowArr (q : Fin g.numEdges → R) : Array R :=
  let E := g.edges.toArray
  (List.finRange g.numEdges).foldl (fun A j => g.addEdge E q A j) (Array.replicate n 0)

/-- The checker's `outflowArrQ` (over `ℚ`, in `Defs`) is `outflowArr`. -/
theorem outflowArrQ_eq (q : Fin g.numEdges → ℚ) :
    outflowArrQ g q = outflowArr g q :=
  by simp only [outflowArrQ, outflowArr, Englib.FinGraph.addEdgeQ_eq]

/-- Adding one edge keeps the size and adds its share at each vertex. -/
theorem addEdge_spec (q : Fin g.numEdges → R) (A : Array R) (hA : A.size = n)
    (j : Fin g.numEdges) (i : Fin n) :
    (g.addEdge g.edges.toArray q A j).size = n ∧
      (g.addEdge g.edges.toArray q A j)[i.val]?.getD 0 = A[i.val]?.getD 0 + g.contrib q j i := by
  have hE : g.edges.toArray[j.val]? = some (g.edge j) := by simp [FinGraph.edge]
  have hi : i.val < A.size := hA ▸ i.isLt
  refine ⟨by simp [addEdge, hA], ?_⟩
  simp only [addEdge, hE, contrib, Array.getElem?_modify, Array.getElem?_eq_getElem hi]
  split_ifs <;> simp_all [Fin.ext_iff]
  ring

/-- After a list of edges, each total is the start value plus the shares of those edges. -/
theorem foldl_addEdge (q : Fin g.numEdges → R) (L : List (Fin g.numEdges)) :
    ∀ (A : Array R), A.size = n → ∀ i : Fin n,
      (L.foldl (g.addEdge g.edges.toArray q) A).size = n ∧
        (L.foldl (g.addEdge g.edges.toArray q) A)[i.val]?.getD 0 =
          A[i.val]?.getD 0 + (L.map fun j => g.contrib q j i).sum := by
  induction L with
  | nil => intro A hA i; simp [hA]
  | cons j L ih =>
    intro A hA i
    obtain ⟨hs, hv⟩ := g.addEdge_spec q A hA j i
    obtain ⟨hs', hv'⟩ := ih (g.addEdge g.edges.toArray q A j) hs i
    refine ⟨by simpa using hs', ?_⟩
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [hv', hv]; ring

/-- **The one-pass totals are the net outflows.** -/
theorem outflowArr_eq (q : Fin g.numEdges → R) (i : Fin n) :
    (g.outflowArr q)[i.val]?.getD 0 = g.netOutflow q i := by
  obtain ⟨_, h⟩ := g.foldl_addEdge q (List.finRange g.numEdges) (Array.replicate n 0)
    (by simp) i
  rw [outflowArr, h]
  have h0 : (Array.replicate n (0 : R))[i.val]?.getD 0 = 0 := by simp
  rw [h0, zero_add, netOutflow, ← List.sum_ofFn, List.ofFn_eq_map]
  rfl

/-- The balance check as one pass over the edges, then one pass over the vertices (fast on
large networks). -/
def conservesB [DecidableEq R] (q : Fin g.numEdges → R) (s : Fin n → R) : Bool :=
  let A := g.outflowArr q
  (List.finRange n).all fun i => decide (A[i.val]?.getD 0 = s i)

/-- The checker's `conservesBQ` (over `ℚ`, in `Defs`) is `conservesB`. -/
theorem conservesBQ_eq (q : Fin g.numEdges → ℚ) (s : Fin n → ℚ) :
    conservesBQ g q s = conservesB g q s :=
  by simp only [conservesBQ, conservesB, Englib.FinGraph.outflowArrQ_eq]

/-- **The fast check is exact**: it says yes exactly when the flow conserves `s`. -/
theorem conservesB_iff [DecidableEq R] (q : Fin g.numEdges → R) (s : Fin n → R) :
    g.conservesB q s = true ↔ g.Conserves q s := by
  simp [conservesB, Conserves, outflowArr_eq]

/-- Whether a flow conserves `s` is decided by the fast check. -/
instance [DecidableEq R] (q : Fin g.numEdges → R) (s : Fin n → R) :
    Decidable (g.Conserves q s) :=
  decidable_of_iff _ (g.conservesB_iff q s)

/-- **Tellegen's identity**: for any potentials `p`,
`Σᵢ p i · netOutflow q i = Σₑ q e · (p u − p v)`. -/
theorem sum_mul_netOutflow (q : Fin g.numEdges → R) (p : Fin n → R) :
    ∑ i, p i * g.netOutflow q i = ∑ j, q j * (p (g.edge j).u - p (g.edge j).v) := by
  simp only [netOutflow, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  ring

/-- The net outflows sum to zero: every edge leaves one vertex and enters
another. -/
theorem sum_netOutflow (q : Fin g.numEdges → R) : ∑ i, g.netOutflow q i = 0 := by
  have h := g.sum_mul_netOutflow q (fun _ => 1)
  simp only [one_mul, sub_self, mul_zero, Finset.sum_const_zero] at h
  exact h

variable {g}

/-- **Global balance**: if `q` conserves `s`, the injections sum to zero. -/
theorem Conserves.sum_eq_zero {q : Fin g.numEdges → R} {s : Fin n → R} (h : g.Conserves q s) :
    ∑ i, s i = 0 := by
  rw [← g.sum_netOutflow q]
  exact Finset.sum_congr rfl fun i _ => (h i).symm

/-- **Tellegen's theorem**: if `q` conserves `s`, then for any potentials `p`,
`Σₑ q e · (p u − p v) = Σᵢ p i · s i`. -/
theorem Conserves.tellegen {q : Fin g.numEdges → R} {s : Fin n → R} (h : g.Conserves q s)
    (p : Fin n → R) :
    ∑ j, q j * (p (g.edge j).u - p (g.edge j).v) = ∑ i, p i * s i := by
  rw [← g.sum_mul_netOutflow q p]
  exact Finset.sum_congr rfl fun i _ => by rw [h i]

/-! ### Directed walks are unit flows -/

variable (g)

theorem netOutflow_add (q₁ q₂ : Fin g.numEdges → R) (i : Fin n) :
    g.netOutflow (q₁ + q₂) i = g.netOutflow q₁ i + g.netOutflow q₂ i := by
  simp only [netOutflow, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

/-- A unit flow on edge `j` leaves `u` and enters `v`. -/
theorem netOutflow_single (j : Fin g.numEdges) (i : Fin n) :
    g.netOutflow (fun k => if k = j then (1 : R) else 0) i =
      (if (g.edge j).u = i then 1 else 0) - (if (g.edge j).v = i then 1 else 0) := by
  simp only [netOutflow, Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single j, Finset.sum_eq_single j]
  · simp
  · intro k _ hk; simp [hk]
  · simp
  · intro k _ hk; simp [hk]
  · simp

variable {g}

/-- **A walk is a unit flow**: the edge counts of a directed walk from `a` to
`b` conserve the injections `[a] − [b]`. -/
theorem IsWalk.conserves {a b : Fin n} {js : List (Fin g.numEdges)} (h : g.IsWalk a b js) :
    g.Conserves (fun j => (js.count j : R))
      (fun i => (if a = i then 1 else 0) - (if b = i then 1 else 0)) := by
  induction js generalizing a with
  | nil =>
    intro i
    simp only [IsWalk] at h
    subst h
    simp [netOutflow]
  | cons j js ih =>
    obtain ⟨hu, hw⟩ := h
    intro i
    have hsplit : (fun k => ((j :: js).count k : R)) =
        (fun k => if k = j then (1 : R) else 0) + fun k => (js.count k : R) := by
      funext k
      simp only [List.count_cons, Pi.add_apply, beq_iff_eq]
      split_ifs with h1 h2 h2
      · subst h1; push_cast; ring
      · exact absurd h1.symm h2
      · exact absurd h2.symm h1
      · push_cast; ring
    rw [hsplit, netOutflow_add, netOutflow_single, ih hw i, hu]
    ring

/-- **Potentials telescope along a walk**: `Σ_j x_j (π u − π v) = π a − π b`
for the edge counts `x` of a walk from `a` to `b`. -/
theorem IsWalk.telescope {a b : Fin n} {js : List (Fin g.numEdges)} (h : g.IsWalk a b js)
    (π : Fin n → R) :
    ∑ j, (js.count j : R) * (π (g.edge j).u - π (g.edge j).v) = π a - π b := by
  rw [h.conserves.tellegen π]
  simp [mul_sub, Finset.sum_sub_distrib]

/-- **Weak duality along a walk**: if every edge cost is at most the potential
drop along the edge, the cost of a walk from `a` to `b` is at most
`π a − π b`. -/
theorem IsWalk.cost_le {K : Type} [AddCommGroup K] [PartialOrder K] [IsOrderedAddMonoid K]
    {a b : Fin n} {js : List (Fin g.numEdges)} (h : g.IsWalk a b js) (w : Fin g.numEdges → K)
    (π : Fin n → K) (hw : ∀ j, w j ≤ π (g.edge j).u - π (g.edge j).v) :
    (js.map w).sum ≤ π a - π b := by
  induction js generalizing a with
  | nil =>
    simp only [IsWalk] at h
    simp [h]
  | cons j js ih =>
    obtain ⟨hu, hw'⟩ := h
    simp only [List.map_cons, List.sum_cons]
    have := add_le_add (hw j) (ih hw')
    rw [hu] at this
    calc w j + (js.map w).sum ≤ π a - π (g.edge j).v + (π (g.edge j).v - π b) := this
      _ = π a - π b := by abel

end FinGraph

end Englib
