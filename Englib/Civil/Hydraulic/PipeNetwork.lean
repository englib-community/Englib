/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Englib.Core.FlowNetwork
public import Englib.Civil.Hydraulic.PipeNetwork.Defs

/-!
# Water distribution networks (steady state)

A pipe network has junctions with water demands and reservoirs with fixed
hydraulic heads, joined by pipes. In steady state:

* **continuity**: at every junction, the flow leaving through the pipes
  equals minus the demand (water is withdrawn there);
* **energy**: along every pipe `e = (u, v)` the head drop equals the head
  loss, `H u − H v = r e · Q e · |Q e|` (Darcy–Weisbach or Manning form with
  a constant resistance `r e > 0`; the loss opposes the flow).

Looped networks generally have irrational solutions, so an exact rational
certificate rarely exists. A state is therefore checked **exactly for
continuity** and **within an explicit tolerance for energy**:
`|H u − H v − r Q |Q|| ≤ tol` on every pipe. The theorems below hold for
every such state, and become the exact balance laws when `tol = 0` (e.g. for
branched networks).

## Main definitions

* `PipeNetwork n K`: graph, pipe resistances, reservoirs, reservoir heads,
  demands.
* `PipeNetwork.State`: pipe flows and nodal heads; `State.supply`: the water
  each reservoir delivers.
* `PipeNetwork.State.Valid tol` (decidable over `ℚ`).
* `PipeNetwork.State.Balanced`: continuity and reservoir heads only, for any head-loss law
  (`Civil.Hydraulic.HeadLossLaw`).

## Main statements

* `State.Valid.total_supply`: reservoirs supply exactly the total demand.
* `State.Valid.power_balance`: Tellegen's theorem,
  `Σₑ Q e (H u − H v) = Σᵢ H i (supply i − demand i)`.
* `State.Valid.dissipation_ge`: the hydraulic power dissipated in the pipes
  is at least `Σₑ r e |Q e|³ − tol Σₑ |Q e|`; for `tol = 0` it is
  nonnegative.
* `State.Valid.head_lt_of_flow_pos`: **certified flow direction**, if
  `Q e > 0` and `r e Q e² > tol`, the head drops along `e`.

## Implementation notes

Units must be coherent, e.g. heads in m, flows in m³/s, resistances in
s²/m⁵. The model is steady, incompressible flow with constant resistances;
minor losses, pumps, valves, transients (water hammer) and the dependence of
the friction factor on the Reynolds number are outside the statement.

## Tags

hydraulics, pipe network, water distribution, continuity, head loss

## Summary

- Contents: water distribution networks: reservoirs, demands, a named head-loss law
- Results: **mass balance**, **power balance**, dissipation bound, certified flow direction, for
  states with an explicit energy tolerance

## Field

ANZSRC 2020 `400513`
-/

@[expose] public section

open Finset

namespace Englib

/-- A water distribution network (see the module docstring). -/
structure PipeNetwork (n : ℕ) (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    where
  /-- Pipes; `e = (u, v)` is oriented from `u` to `v`. -/
  graph : FinGraph n
  /-- Resistance of each pipe: head loss `r Q |Q|`. -/
  resistance : Fin graph.numEdges → K
  /-- Resistances are positive. -/
  resistance_pos : ∀ j, 0 < resistance j
  /-- Reservoir (fixed-head) nodes; all others are junctions. -/
  reservoir : Fin n → Bool
  /-- Head of each reservoir (ignored at junctions). -/
  reservoirHead : Fin n → K
  /-- Water withdrawn at each node. -/
  demand : Fin n → K

namespace PipeNetwork

variable {n : ℕ} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable (N : PipeNetwork n K)

/-- Head loss `r Q |Q|` of pipe `j` carrying flow `Q`. -/
def headLoss (j : Fin N.graph.numEdges) (Q : K) : K := N.resistance j * Q * |Q|

/-- `Q · (r Q |Q|) = r |Q|³`. -/
theorem flow_mul_headLoss (j : Fin N.graph.numEdges) (Q : K) :
    Q * N.headLoss j Q = N.resistance j * |Q| ^ 3 := by
  unfold headLoss
  have : Q * Q = |Q| * |Q| := (abs_mul_abs_self Q).symm
  calc Q * (N.resistance j * Q * |Q|) = N.resistance j * (Q * Q) * |Q| := by ring
    _ = N.resistance j * |Q| ^ 3 := by rw [this]; ring

/-- A hydraulic state: pipe flows and nodal heads. -/
structure State where
  /-- Flow in each pipe, positive from `u` to `v`. -/
  flow : Fin N.graph.numEdges → K
  /-- Hydraulic head at each node. -/
  head : Fin n → K

namespace State

variable {N}

/-- Water supplied by each reservoir: what leaves it through the pipes plus
its own demand (zero at junctions). -/
def supply (S : N.State) (i : Fin n) : K :=
  if N.reservoir i then N.graph.netOutflow S.flow i + N.demand i else 0

/-- Head drop along pipe `j`, from `u` to `v`. -/
def drop (S : N.State) (j : Fin N.graph.numEdges) : K :=
  S.head (N.graph.edge j).u - S.head (N.graph.edge j).v

/-- The head drop along pipe `j`, reading the pipe from the array `E` (one step each; fast
on large networks). With `E` the network's pipes, it is `drop` (`dropFast_eq`). -/
def dropFast (S : N.State) (E : Array (Edge n)) (j : Fin N.graph.numEdges) : K :=
  match E[j.val]? with
  | some e => S.head e.u - S.head e.v
  | none => 0

/-- Reading the pipes from their array gives the same head drop. -/
theorem dropFast_eq (S : N.State) (j : Fin N.graph.numEdges) :
    S.dropFast N.graph.edges.toArray j = S.drop j := by
  simp [dropFast, drop, FinGraph.edge]

/-- A valid state within tolerance `tol`: continuity at every junction,
reservoir heads as given, and every pipe's head drop within `tol` of its
head loss. -/
def Valid (S : N.State) (tol : K) : Prop :=
  (∀ i, N.reservoir i = false → N.graph.netOutflow S.flow i = -N.demand i) ∧
    (∀ i, N.reservoir i = true → S.head i = N.reservoirHead i) ∧
    ∀ j, |S.drop j - N.headLoss j (S.flow j)| ≤ tol

instance [DecidableEq K] (S : N.State) (tol : K) : Decidable (S.Valid tol) := by
  unfold Valid; infer_instance

/-- **Balanced**: continuity at every junction and reservoir heads as given. This part does not
depend on the head-loss law. -/
def Balanced (S : N.State) : Prop :=
  (∀ i, N.reservoir i = false → N.graph.netOutflow S.flow i = -N.demand i) ∧
    ∀ i, N.reservoir i = true → S.head i = N.reservoirHead i

instance [DecidableEq K] (S : N.State) : Decidable S.Balanced := by
  unfold Balanced; infer_instance

/-- The balance check as one pass over the pipes, then one pass over the nodes (fast on large
networks). -/
def balancedB [DecidableEq K] (S : N.State) : Bool :=
  let A := N.graph.outflowArr S.flow
  (List.finRange n).all fun i =>
    if N.reservoir i then decide (S.head i = N.reservoirHead i)
    else decide (A[i.val]?.getD 0 = -N.demand i)

variable {S : N.State} {tol : K}

/-- **The fast check is sound**: when it says yes, the state is balanced. -/
theorem balanced_of_balancedB [DecidableEq K] (h : S.balancedB = true) : S.Balanced := by
  simp only [balancedB, List.all_eq_true, List.mem_finRange, true_implies] at h
  constructor
  · intro i hr
    have := h i
    rw [hr] at this
    simp only [Bool.false_eq_true, ite_false, decide_eq_true_eq] at this
    rwa [FinGraph.outflowArr_eq] at this
  · intro i hr
    have := h i
    rw [hr] at this
    simpa using this

/-- A valid state is balanced. -/
theorem Valid.balanced (h : S.Valid tol) : S.Balanced := ⟨h.1, h.2.1⟩

/-- A balanced state conserves water, with injections `supply − demand`. -/
theorem Balanced.conserves (h : S.Balanced) :
    N.graph.Conserves S.flow fun i => S.supply i - N.demand i := by
  intro i
  unfold supply
  by_cases hr : N.reservoir i = true
  · simp [hr]
  · simp [hr, h.1 i (by simpa using hr)]

/-- **Mass balance** (any head-loss law): the reservoirs supply exactly the total demand. -/
theorem Balanced.total_supply (h : S.Balanced) : ∑ i, S.supply i = ∑ i, N.demand i := by
  have := h.conserves.sum_eq_zero
  rw [Finset.sum_sub_distrib, sub_eq_zero] at this
  exact this

/-- **Power balance** (Tellegen, any head-loss law). -/
theorem Balanced.power_balance (h : S.Balanced) :
    ∑ j, S.flow j * S.drop j = ∑ i, S.head i * (S.supply i - N.demand i) :=
  h.conserves.tellegen S.head

/-- A valid state conserves water, with injections `supply − demand`. -/
theorem Valid.conserves (h : S.Valid tol) :
    N.graph.Conserves S.flow fun i => S.supply i - N.demand i := by
  intro i
  unfold supply
  by_cases hr : N.reservoir i = true
  · simp [hr]
  · simp [hr, h.1 i (by simpa using hr)]

/-- **Mass balance**: the reservoirs supply exactly the total demand. -/
theorem Valid.total_supply (h : S.Valid tol) : ∑ i, S.supply i = ∑ i, N.demand i := by
  have := h.conserves.sum_eq_zero
  rw [Finset.sum_sub_distrib, sub_eq_zero] at this
  exact this

/-- **Power balance** (Tellegen): the hydraulic power carried by the pipes
equals the power injected at the nodes. -/
theorem Valid.power_balance (h : S.Valid tol) :
    ∑ j, S.flow j * S.drop j = ∑ i, S.head i * (S.supply i - N.demand i) :=
  h.conserves.tellegen S.head

/-- **Dissipation**: the power dissipated in pipe `j` is at least
`r |Q|³ − tol |Q|`. -/
theorem Valid.flow_mul_drop_ge (h : S.Valid tol) (j : Fin N.graph.numEdges) :
    N.resistance j * |S.flow j| ^ 3 - tol * |S.flow j| ≤ S.flow j * S.drop j := by
  have hj := h.2.2 j
  set Q := S.flow j
  set e := S.drop j - N.headLoss j Q
  have hQe : -(tol * |Q|) ≤ Q * e := by
    have h1 : |Q * e| ≤ tol * |Q| := by
      rw [abs_mul, mul_comm tol]; exact mul_le_mul_of_nonneg_left hj (abs_nonneg Q)
    linarith [neg_abs_le (Q * e)]
  have : Q * S.drop j = N.resistance j * |Q| ^ 3 + Q * e := by
    rw [← N.flow_mul_headLoss j Q]; simp only [e]; ring
  linarith

/-- **Total dissipation**: `Σₑ Q e (H u − H v) ≥ Σₑ (r e |Q e|³ − tol |Q e|)`. -/
theorem Valid.dissipation_ge (h : S.Valid tol) :
    ∑ j, (N.resistance j * |S.flow j| ^ 3 - tol * |S.flow j|) ≤ ∑ j, S.flow j * S.drop j :=
  Finset.sum_le_sum fun j _ => h.flow_mul_drop_ge j

/-- For an exact state (`tol = 0`), the pipes dissipate energy: the power
delivered by the reservoirs is at least the power withdrawn at the demands,
`Σᵢ H i (supply i − demand i) ≥ 0`. -/
theorem Valid.power_nonneg (h : S.Valid 0) :
    0 ≤ ∑ i, S.head i * (S.supply i - N.demand i) := by
  rw [← h.power_balance]
  refine le_trans (Finset.sum_nonneg fun j _ => ?_) h.dissipation_ge
  have := (N.resistance_pos j).le
  simp only [zero_mul, sub_zero]
  positivity

/-- **Certified flow direction**: if `Q e > 0` and `r e Q e² > tol`, the head
drops from `u` to `v` along pipe `e`. -/
theorem Valid.head_lt_of_flow_pos (h : S.Valid tol) {j : Fin N.graph.numEdges}
    (hQ : 0 < S.flow j) (hbig : tol < N.resistance j * S.flow j ^ 2) :
    S.head (N.graph.edge j).v < S.head (N.graph.edge j).u := by
  have hj := (abs_le.1 (h.2.2 j)).1
  have hl : N.headLoss j (S.flow j) = N.resistance j * S.flow j ^ 2 := by
    unfold headLoss; rw [abs_of_pos hQ]; ring
  have : 0 < S.drop j := by linarith
  unfold drop at this
  linarith

end State

end PipeNetwork

namespace PipeNetworkQ

variable {n : ℕ} (N : PipeNetworkQ n)

/-- The model's network, once the resistances are known to be positive. -/
def toNet (h : ∀ j, 0 < N.resistance j) : PipeNetwork n ℚ :=
  { N with resistance_pos := h }

namespace State

variable {N} {h : ∀ j, 0 < N.resistance j}

/-- The model's state. -/
def toState (S : N.State) (h : ∀ j, 0 < N.resistance j) : (N.toNet h).State := ⟨S.flow, S.head⟩

/-- The checker's head drop is the model's. -/
theorem dropFast_eq (S : N.State) (E : Array (Edge n)) (j : Fin N.graph.numEdges) :
    S.dropFast E j = (S.toState h).dropFast E j := rfl

/-- **The checker's balance check is the model's.** -/
theorem balancedB_eq (S : N.State) : S.balancedB = (S.toState h).balancedB := by
  simp only [balancedB, PipeNetwork.State.balancedB, toState, toNet, FinGraph.outflowArrQ_eq]
  congr 1

end State

end PipeNetworkQ

end Englib
