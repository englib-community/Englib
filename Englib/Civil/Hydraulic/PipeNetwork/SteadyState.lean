/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Civil.Hydraulic.PipeNetwork
public import Englib.Civil.Hydraulic.HeadLossLaw
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.InnerProductSpace.NormPow
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Water distribution networks: the exact steady state, and the pressure at the nodes

A certificate gives rational flows and heads that meet the energy equation of each pipe within a
tolerance only. The network has an exact steady state too, over the real numbers, and an engineer
wants the pressure of that one. This module proves that it exists, that it is unique, and how
close the certified heads are to it.

**The distance.** With `J` junctions and the tolerance `tol` on each pipe, every certified head is
within `J · tol` of the exact one, for any head-loss law that grows with the flow, whatever the
resistances. The reason: take the nodes whose error is more than some level `t ≥ 0`. No reservoir
is among them, so both states bring the same net flow out of this group. If the error dropped by
more than `tol` along every pipe that leaves the group, all those pipes would carry more flow in
the certified state than in the exact one, which is impossible. So the errors, sorted from 0, grow
by steps of at most `tol`, and there are at most `J` steps. A chain of pipes, each with the error
`tol`, reaches this bound.

## Main definitions

* `PipeNetwork.SteadyState`: exact flows and heads over `ℝ`: continuity at every junction, the
  reservoirs' heads, and the law's head loss on every pipe.
* `PipeNetwork.Fed`: every node is linked to a reservoir by pipes.
* `PressureLimits.Holds`: the pressure head of every node with a limit keeps it.

## Main statements

* `PipeNetwork.exists_steadyState`: an exact steady state exists (as soon as some flows balance).
* `PipeNetwork.SteadyState.head_dist_le`: **certified heads are within `J · tol` of the exact
  ones**, when every junction is linked to a reservoir.
* `PipeNetwork.SteadyState.unique`: then the exact steady state is unique.
* `PipeNetworkQ.State.pressure_of_pressureB`: **the pressure limits hold in the one exact
  steady state**, when the check `pressureB` says yes.

## Implementation notes

Without a link to a reservoir the pressure is not determined: a separate loop with no demand
balances at any head. So the check refuses it.

The pressure head `H − z` is the pressure divided by the specific weight of water; the head of
the water's speed is neglected, as usual in networks. The limits are checked at the nodes, not at
a high point between two of them, and for the given demands only. Pumps, valves, minor losses,
leaks that depend on the pressure and transients are not in the model. A demand that the network
cannot serve at a sufficient pressure is still taken as served: the check then refuses.

## Tags

hydraulics, pipe network, pressure, steady state, existence, uniqueness, error bound

## Summary

- Contents: the exact steady state of a water network, over the reals; limits on the pressure at
  the nodes
- Results: **it exists and is unique**; **the certified heads are within (junctions × tolerance)
  of it**, so pressure limits proved with that margin hold in it

## Field

ANZSRC 2020 `400513`
-/

@[expose] public section

open Finset

namespace Englib

namespace HeadLossLaw

/-- The exponent of `|Q|` is not negative. -/
theorem e_nonneg (L : HeadLossLaw) : 0 ≤ L.e := by unfold e; positivity

/-- The loss is odd: the reversed flow loses the opposite head. -/
theorem loss_neg (L : HeadLossLaw) (r Q : ℝ) : L.loss r (-Q) = -L.loss r Q := by
  simp [loss]

/-- **More flow, more loss**: the head loss grows strictly with the (signed) flow. -/
theorem loss_strictMono (L : HeadLossLaw) {r : ℝ} (hr : 0 < r) : StrictMono (L.loss r) := by
  have key : ∀ a b : ℝ, 0 ≤ a → a < b → L.loss r a < L.loss r b := by
    intro a b ha hab
    have hb : 0 < b := ha.trans_lt hab
    unfold loss
    rw [abs_of_nonneg ha, abs_of_pos hb]
    have h1 : a ^ L.e ≤ b ^ L.e := Real.rpow_le_rpow ha hab.le L.e_nonneg
    have h2 : 0 < b ^ L.e := Real.rpow_pos_of_pos hb _
    calc r * a * a ^ L.e ≤ r * a * b ^ L.e := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ < r * b * b ^ L.e :=
        mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hab hr) h2
  intro a b hab
  rcases le_or_gt 0 a with ha | ha
  · exact key a b ha hab
  · rcases le_or_gt b 0 with hb | hb
    · have := key (-b) (-a) (by linarith) (by linarith)
      rw [loss_neg, loss_neg] at this
      linarith
    · have h1 := L.loss_pos hr hb
      have h2 := L.loss_pos hr (neg_pos.2 ha)
      rw [loss_neg] at h2
      linarith

end HeadLossLaw

namespace FinGraph

variable {n : ℕ} (g : FinGraph n)

/-- The difference of two flows leaves each vertex with the difference of the net outflows. -/
theorem netOutflow_sub {R : Type} [CommRing R] (q₁ q₂ : Fin g.numEdges → R) (i : Fin n) :
    g.netOutflow (fun j => q₁ j - q₂ j) i = g.netOutflow q₁ i - g.netOutflow q₂ i := by
  simp only [netOutflow, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

/-- A walk that starts outside a group of vertices and ends inside crosses its border: some edge
has one end in the group and one outside. -/
theorem Reach.exists_crossing {g : FinGraph n} {a b : Fin n} (h : g.Reach a b) (S : Fin n → Prop)
    (ha : ¬ S a) (hb : S b) :
    ∃ j : Fin g.numEdges, (S (g.edge j).u ∧ ¬ S (g.edge j).v) ∨
      (¬ S (g.edge j).u ∧ S (g.edge j).v) := by
  induction h with
  | refl => exact absurd hb ha
  | @tail i k _ hadj ih =>
    by_cases hi : S i
    · exact ih hi
    · obtain ⟨e, he, hor⟩ := hadj
      obtain ⟨j, hj⟩ := List.get_of_mem he
      refine ⟨j, ?_⟩
      have hj' : g.edge j = e := hj
      rw [hj']
      rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr ⟨hi, hb⟩
      · exact Or.inl ⟨hb, hi⟩

/-- **A flow without a net exit cannot leave a group everywhere.** If `q` has no net outflow at
the vertices of `S`, and some edge crosses the border of `S`, then not every crossing edge
carries flow outwards. -/
theorem exists_crossing_not_out (q : Fin g.numEdges → ℝ) (S : Fin n → Prop)
    (hq : ∀ i, S i → g.netOutflow q i = 0)
    (hc : ∃ j : Fin g.numEdges, (S (g.edge j).u ∧ ¬ S (g.edge j).v) ∨
      (¬ S (g.edge j).u ∧ S (g.edge j).v)) :
    ∃ j : Fin g.numEdges, (S (g.edge j).u ∧ ¬ S (g.edge j).v ∧ q j ≤ 0) ∨
      (¬ S (g.edge j).u ∧ S (g.edge j).v ∧ 0 ≤ q j) := by
  classical
  by_contra hno
  push Not at hno
  have h0 : ∑ j, q j * ((if S (g.edge j).u then (1 : ℝ) else 0) -
      (if S (g.edge j).v then 1 else 0)) = 0 := by
    rw [← g.sum_mul_netOutflow q (fun i => if S i then (1 : ℝ) else 0)]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : S i
    · simp [hq i hi]
    · simp [hi]
  have hterm : ∀ j, 0 ≤ q j * ((if S (g.edge j).u then (1 : ℝ) else 0) -
      (if S (g.edge j).v then 1 else 0)) := by
    intro j
    by_cases hu : S (g.edge j).u <;> by_cases hv : S (g.edge j).v
    · rw [ite_eq_left hu, ite_eq_left hv, sub_self, mul_zero]
    · rw [ite_eq_left hu, ite_eq_right hv]; linarith [(hno j).1 hu hv]
    · rw [ite_eq_right hu, ite_eq_left hv]; linarith [(hno j).2 hu hv]
    · rw [ite_eq_right hu, ite_eq_right hv, sub_self, mul_zero]
  obtain ⟨j, hj⟩ := hc
  have hz := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hterm j).1 h0 j (mem_univ j)
  rcases hj with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · rw [ite_eq_left hu, ite_eq_right hv] at hz
    linarith [(hno j).1 hu hv]
  · rw [ite_eq_right hu, ite_eq_left hv] at hz
    linarith [(hno j).2 hu hv]

end FinGraph

namespace PipeNetwork

variable {n : ℕ} (N : PipeNetwork n ℚ)

/-- **The exact steady state** of the network under the head-loss law `L`, over `ℝ`: continuity at
every junction, the given head at every reservoir, and on every pipe a head drop equal to the
head loss of its flow. -/
structure SteadyState (L : HeadLossLaw) (Q : Fin N.graph.numEdges → ℝ) (H : Fin n → ℝ) :
    Prop where
  /-- What leaves a junction through the pipes is minus its demand. -/
  continuity : ∀ i, N.reservoir i = false → N.graph.netOutflow Q i = -(N.demand i : ℝ)
  /-- Each reservoir has its given head. -/
  fixed : ∀ i, N.reservoir i = true → H i = N.reservoirHead i
  /-- The head drop of each pipe is its head loss. -/
  energy : ∀ j, H (N.graph.edge j).u - H (N.graph.edge j).v = L.loss (N.resistance j) (Q j)

/-- **Every node is linked to a reservoir by pipes** (a reservoir, to itself). -/
def Fed : Prop := ∀ i, ∃ s, N.reservoir s = true ∧ N.graph.Reach s i

/-- The number of junctions (nodes that are not reservoirs). -/
def junctions : ℕ := (univ.filter fun i => N.reservoir i = false).card

variable {N}

/-- One side of the distance: a head error `d`, zero at the reservoirs, that comes with a change
of flow `q` without net outflow at the junctions, is at most `J · tol`, when every pipe whose
error drops by more than `tol` carries more flow that way. -/
theorem error_le (hF : N.Fed) {q : Fin N.graph.numEdges → ℝ} {d : Fin n → ℝ} {tol : ℝ}
    (htol : 0 ≤ tol) (hq : ∀ i, N.reservoir i = false → N.graph.netOutflow q i = 0)
    (hd : ∀ i, N.reservoir i = true → d i = 0)
    (hpos : ∀ j, tol < d (N.graph.edge j).u - d (N.graph.edge j).v → 0 < q j)
    (hneg : ∀ j, tol < d (N.graph.edge j).v - d (N.graph.edge j).u → q j < 0) (i : Fin n) :
    d i ≤ N.junctions * tol := by
  classical
  -- a level `t ≥ 0` below some error has an error just above it
  have step : ∀ t : ℝ, 0 ≤ t → (∃ i, t < d i) → ∃ a, t < d a ∧ d a ≤ t + tol := by
    rintro t ht ⟨b, hb⟩
    obtain ⟨s, hs, hr⟩ := hF b
    have hs0 : ¬ t < d s := by rw [hd s hs]; exact not_lt.2 ht
    obtain ⟨j, hj⟩ := N.graph.exists_crossing_not_out q (fun i => t < d i)
      (fun i hi => hq i (by
        by_contra hres
        rw [hd i (by simpa using hres)] at hi
        exact absurd hi (not_lt.2 ht)))
      (hr.exists_crossing (fun i => t < d i) hs0 hb)
    rcases hj with ⟨hu, hv, hle⟩ | ⟨hu, hv, hle⟩
    · refine ⟨_, hu, ?_⟩
      by_contra hgap
      exact absurd (hpos j (by linarith [not_lt.1 hv, not_le.1 hgap])) (not_lt.2 hle)
    · refine ⟨_, hv, ?_⟩
      by_contra hgap
      exact absurd (hneg j (by linarith [not_lt.1 hu, not_le.1 hgap])) (not_lt.2 hle)
  -- so `k` steps pass at least `k` nodes
  have count : ∀ k : ℕ, (∃ i, k * tol < d i) →
      k ≤ (univ.filter fun i => 0 < d i ∧ d i ≤ k * tol).card := by
    intro k
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      rintro ⟨b, hb⟩
      push_cast at hb
      have hk : (0 : ℝ) ≤ k * tol := by positivity
      have hb' : (k : ℝ) * tol < d b := by linarith
      obtain ⟨a, ha1, ha2⟩ := step _ hk ⟨b, hb'⟩
      refine Nat.succ_le_of_lt (lt_of_le_of_lt (ih ⟨b, hb'⟩) (Finset.card_lt_card ?_))
      refine (Finset.ssubset_iff_of_subset fun i hi => ?_).2 ⟨a, ?_, ?_⟩
      · simp only [mem_filter, mem_univ, true_and] at hi ⊢
        push_cast
        exact ⟨hi.1, by linarith [hi.2]⟩
      · simp only [mem_filter, mem_univ, true_and]
        push_cast
        exact ⟨by linarith, by linarith⟩
      · simp only [mem_filter, mem_univ, true_and, not_and, not_le]
        exact fun _ => ha1
  by_contra hlt
  have hlt := not_le.1 hlt
  have hc := count N.junctions ⟨i, hlt⟩
  have hi0 : 0 < d i := lt_of_le_of_lt (by positivity) hlt
  have hss : (univ.filter fun k => 0 < d k ∧ d k ≤ N.junctions * tol).card < N.junctions := by
    refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun k hk => ?_).2 ⟨i, ?_, ?_⟩)
    · simp only [mem_filter, mem_univ, true_and] at hk ⊢
      by_contra hres
      have := hd k (by simpa using hres)
      linarith [hk.1]
    · simp only [mem_filter, mem_univ, true_and]
      by_contra hres
      have := hd i (by simpa using hres)
      linarith
    · simp only [mem_filter, mem_univ, true_and, not_and, not_le]
      exact fun _ => hlt
  omega

namespace SteadyState

variable {L : HeadLossLaw} {Q : Fin N.graph.numEdges → ℝ} {H : Fin n → ℝ}

/-- **The certified heads are close to the exact ones.** Flows `Q'` and heads `H'` that balance at
every junction, have the reservoirs' heads and meet the energy equation within `tol` on every
pipe have each head within `J · tol` of the exact steady state's, with `J` the number of
junctions. Every node must be linked to a reservoir. Nothing is said about the flows. -/
theorem head_dist_le (hS : N.SteadyState L Q H) (hF : N.Fed) {tol : ℝ} (htol : 0 ≤ tol)
    {Q' : Fin N.graph.numEdges → ℝ} {H' : Fin n → ℝ}
    (hc : ∀ i, N.reservoir i = false → N.graph.netOutflow Q' i = -(N.demand i : ℝ))
    (hr : ∀ i, N.reservoir i = true → H' i = N.reservoirHead i)
    (he : ∀ j, |H' (N.graph.edge j).u - H' (N.graph.edge j).v -
      L.loss (N.resistance j) (Q' j)| ≤ tol) (i : Fin n) :
    |H' i - H i| ≤ N.junctions * tol := by
  have mono (j) : StrictMono (L.loss (N.resistance j : ℝ)) :=
    L.loss_strictMono (by exact_mod_cast N.resistance_pos j)
  rw [abs_le']
  constructor
  · refine error_le (q := fun j => Q' j - Q j) (d := fun i => H' i - H i) hF htol ?_ ?_ ?_ ?_ i
    · intro i hi; rw [N.graph.netOutflow_sub, hc i hi, hS.continuity i hi, sub_self]
    · intro i hi; simp only [hr i hi, hS.fixed i hi, sub_self]
    · intro j hj
      have := (abs_le.1 (he j)).2
      have h2 := hS.energy j
      exact sub_pos.2 ((mono j).lt_iff_lt.1 (by linarith))
    · intro j hj
      have := (abs_le.1 (he j)).1
      have h2 := hS.energy j
      exact sub_neg.2 ((mono j).lt_iff_lt.1 (by linarith))
  · rw [neg_sub]
    refine error_le (q := fun j => Q j - Q' j) (d := fun i => H i - H' i) hF htol ?_ ?_ ?_ ?_ i
    · intro i hi; rw [N.graph.netOutflow_sub, hc i hi, hS.continuity i hi, sub_self]
    · intro i hi; simp only [hr i hi, hS.fixed i hi, sub_self]
    · intro j hj
      have := (abs_le.1 (he j)).1
      have h2 := hS.energy j
      exact sub_pos.2 ((mono j).lt_iff_lt.1 (by linarith))
    · intro j hj
      have := (abs_le.1 (he j)).2
      have h2 := hS.energy j
      exact sub_neg.2 ((mono j).lt_iff_lt.1 (by linarith))

/-- **The exact steady state is unique**, flows and heads, when every node is linked to a
reservoir. -/
theorem unique (hS : N.SteadyState L Q H) (hF : N.Fed) {Q' : Fin N.graph.numEdges → ℝ}
    {H' : Fin n → ℝ} (hS' : N.SteadyState L Q' H') : Q' = Q ∧ H' = H := by
  have hH : H' = H := by
    funext i
    have := hS.head_dist_le hF le_rfl hS'.continuity hS'.fixed
      (fun j => by rw [hS'.energy j, sub_self, abs_zero]) i
    rw [mul_zero] at this
    exact sub_eq_zero.1 (abs_nonpos_iff.1 this)
  refine ⟨?_, hH⟩
  funext j
  refine (L.loss_strictMono (r := N.resistance j)
    (by exact_mod_cast N.resistance_pos j)).injective ?_
  rw [← hS'.energy j, ← hS.energy j, hH]

end SteadyState

/-! ### Existence -/

/-- A power above 1 grows faster than any line: `a |x| ^ p − c x ≥ |x| − K` for some `K`. -/
private theorem exists_coercive {a p : ℝ} (ha : 0 < a) (hp : 2 ≤ p) (c : ℝ) :
    ∃ K : ℝ, ∀ x : ℝ, |x| - K ≤ a * |x| ^ p - c * x := by
  refine ⟨(|c| + 1) * ((|c| + 1) / a + 1), fun x => ?_⟩
  have hc := abs_nonneg c
  have hcx : c * x ≤ |c| * |x| := by rw [← abs_mul]; exact le_abs_self _
  have hx := abs_nonneg x
  have hM : 0 < (|c| + 1) / a + 1 := by positivity
  rcases le_total ((|c| + 1) / a + 1) |x| with h | h
  · have h1 : 1 ≤ |x| := le_trans (by linarith [div_pos (by linarith : 0 < |c| + 1) ha]) h
    have h2 : |x| ^ (2 : ℝ) ≤ |x| ^ p := Real.rpow_le_rpow_of_exponent_le h1 hp
    rw [Real.rpow_two] at h2
    have h3 : |c| + 1 ≤ a * |x| := by
      have : (|c| + 1) / a ≤ |x| := by linarith
      rwa [div_le_iff₀ ha, mul_comm] at this
    have h4 : (|c| + 1) * |x| ≤ a * |x| ^ p :=
      calc (|c| + 1) * |x| ≤ a * |x| * |x| := mul_le_mul_of_nonneg_right h3 hx
        _ = a * |x| ^ 2 := by ring
        _ ≤ a * |x| ^ p := mul_le_mul_of_nonneg_left h2 ha.le
    have : 0 ≤ (|c| + 1) * ((|c| + 1) / a + 1) := by positivity
    linarith
  · have h1 : 0 ≤ a * |x| ^ p := mul_nonneg ha.le (Real.rpow_nonneg hx _)
    have h2 : (|c| + 1) * |x| ≤ (|c| + 1) * ((|c| + 1) / a + 1) :=
      mul_le_mul_of_nonneg_left h (by linarith)
    linarith

/-- The energy function of one pipe: its derivative is the head loss. -/
private theorem hasDerivAt_content (L : HeadLossLaw) (r x : ℝ) :
    HasDerivAt (fun x => r / (L.e + 2) * |x| ^ (L.e + 2)) (L.loss r x) x := by
  have he := L.e_nonneg
  have h := (hasDerivAt_abs_rpow x (p := L.e + 2) (by linarith)).const_mul (r / (L.e + 2))
  convert h using 1
  unfold HeadLossLaw.loss
  have : L.e + 2 ≠ 0 := by linarith
  rw [show L.e + 2 - 2 = L.e by ring]
  field_simp

/-- **An exact steady state exists**, for any head-loss law and any resistances, as soon as some
flows balance the demands. Its flows are those of least total content, the sum over the pipes of
the integral of the head loss minus the work of the reservoirs; the heads are the multipliers of
the continuity equations. -/
theorem exists_steadyState (N : PipeNetwork n ℚ) (L : HeadLossLaw)
    {Q₀ : Fin N.graph.numEdges → ℝ}
    (h₀ : ∀ i, N.reservoir i = false → N.graph.netOutflow Q₀ i = -(N.demand i : ℝ)) :
    ∃ Q H, N.SteadyState L Q H := by
  classical
  -- the reservoirs' heads, zero elsewhere, and their share of each pipe's head drop
  let h : Fin n → ℝ := fun i => if N.reservoir i then (N.reservoirHead i : ℝ) else 0
  let c : Fin N.graph.numEdges → ℝ := fun j => h (N.graph.edge j).u - h (N.graph.edge j).v
  let ψ : Fin N.graph.numEdges → ℝ → ℝ := fun j x =>
    (N.resistance j : ℝ) / (L.e + 2) * |x| ^ (L.e + 2) - c j * x
  have hr (j) : (0 : ℝ) < N.resistance j := by exact_mod_cast N.resistance_pos j
  have he := L.e_nonneg
  have hψ (j) (x : ℝ) : HasDerivAt (ψ j) (L.loss (N.resistance j) x - c j) x := by
    simpa using
      (hasDerivAt_content L (N.resistance j) x).fun_sub ((hasDerivAt_id' x).const_mul (c j))
  have hψc (j) : Continuous (ψ j) :=
    continuous_iff_continuousAt.2 fun x => (hψ j x).continuousAt
  let Φ : (Fin N.graph.numEdges → ℝ) → ℝ := fun Q => ∑ j, ψ j (Q j)
  have hΦ : Continuous Φ :=
    continuous_finsetSum _ fun j _ => (hψc j).comp (continuous_apply j)
  -- net outflows are linear in the flows
  let A : Fin n → (Fin N.graph.numEdges → ℝ) →ₗ[ℝ] ℝ := fun i =>
    { toFun := fun q => N.graph.netOutflow q i
      map_add' := fun a b => N.graph.netOutflow_add a b i
      map_smul' := fun t q => by
        simp only [FinGraph.netOutflow, Finset.mul_sum, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply]
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs <;> ring }
  let s : Set (Fin N.graph.numEdges → ℝ) :=
    {Q | ∀ i, N.reservoir i = false → A i Q = -(N.demand i : ℝ)}
  have hs : IsClosed s := by
    simp only [s, Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_eq (A i).continuous_of_finiteDimensional continuous_const
  -- the content grows without limit, so it has a least value
  choose K hK using fun j => exists_coercive (a := (N.resistance j : ℝ) / (L.e + 2))
    (p := L.e + 2) (by have := hr j; positivity) (by linarith) (c j)
  have hge (Q : Fin N.graph.numEdges → ℝ) : ‖Q‖ - ∑ j, K j ≤ Φ Q := by
    have h1 : ‖Q‖ ≤ ∑ j, |Q j| := by
      refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun j _ => abs_nonneg _)).2 fun j => ?_
      exact Finset.single_le_sum (f := fun j => |Q j|) (fun j _ => abs_nonneg _) (mem_univ j)
    calc ‖Q‖ - ∑ j, K j ≤ ∑ j, (|Q j| - K j) := by rw [Finset.sum_sub_distrib]; linarith
      _ ≤ Φ Q := Finset.sum_le_sum fun j _ => hK j (Q j)
  obtain ⟨Q, hQs, hQ⟩ := hΦ.continuousOn.exists_isMinOn' (s := s) hs (x₀ := Q₀) h₀ (by
    refine Filter.Eventually.filter_mono inf_le_left ?_
    filter_upwards [tendsto_norm_cocompact_atTop.eventually_ge_atTop (Φ Q₀ + ∑ j, K j)]
      with Q hQ
    linarith [hge Q])
  -- there the content has slope zero along every flow without net outflow at the junctions
  let G : (Fin N.graph.numEdges → ℝ) →ₗ[ℝ] ℝ :=
    ∑ j, (L.loss (N.resistance j) (Q j) - c j) • LinearMap.proj j
  have hG (q) : G q = ∑ j, (L.loss (N.resistance j) (Q j) - c j) * q j := by
    simp [G, LinearMap.sum_apply]
  let B : Fin n → (Fin N.graph.numEdges → ℝ) →ₗ[ℝ] ℝ := fun i => if N.reservoir i then 0 else A i
  have hker : ⨅ i, LinearMap.ker (B i) ≤ LinearMap.ker G := by
    intro q hq
    simp only [Submodule.mem_iInf, LinearMap.mem_ker] at hq ⊢
    have hd : HasDerivAt (fun t : ℝ => Φ (fun j => Q j + t * q j)) (G q) 0 := by
      rw [hG]
      refine HasDerivAt.fun_sum fun j _ => ?_
      have h1 : HasDerivAt (fun t : ℝ => Q j + t * q j) (q j) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (q j)).const_add (Q j)
      have h2 : HasDerivAt (ψ j) (L.loss (N.resistance j) (Q j) - c j) (Q j + 0 * q j) := by
        simpa using hψ j (Q j)
      exact h2.comp (0 : ℝ) h1
    refine IsLocalMin.hasDerivAt_eq_zero (Filter.Eventually.of_forall fun t => ?_) hd
    have hmem : (fun j => Q j + t * q j) ∈ s := by
      intro i hi
      have h1 : A i (Q + t • q) = A i Q + t * A i q := by simp
      have h2 : A i q = 0 := by simpa [B, hi] using hq i
      have h3 : (fun j => Q j + t * q j) = Q + t • q := by
        funext j; simp
      rw [h3, h1, h2, mul_zero, add_zero, hQs i hi]
    simpa using isMinOn_iff.1 hQ _ hmem
  -- so it is a combination of the net outflows, whose factors are the heads
  obtain ⟨m, hm⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1
    (mem_span_of_iInf_ker_le_ker hker)
  let p : Fin n → ℝ := fun i => if N.reservoir i then 0 else m i
  refine ⟨Q, fun i => h i + p i, hQs, fun i hi => by simp [h, p, hi], fun j => ?_⟩
  have h1 : G (fun k => if k = j then 1 else 0) = L.loss (N.resistance j) (Q j) - c j := by
    rw [hG]; simp
  have h2 : G (fun k => if k = j then 1 else 0) =
      p (N.graph.edge j).u - p (N.graph.edge j).v := by
    rw [← hm, LinearMap.sum_apply]
    have h3 : ∀ i, (m i • B i) (fun k => if k = j then 1 else 0) =
        p i * ((if (N.graph.edge j).u = i then 1 else 0) -
          (if (N.graph.edge j).v = i then 1 else 0)) := by
      intro i
      rw [LinearMap.smul_apply, smul_eq_mul]
      by_cases hi : N.reservoir i
      · simp [B, p, hi]
      · have : A i (fun k => if k = j then 1 else 0) =
            (if (N.graph.edge j).u = i then 1 else 0) -
              (if (N.graph.edge j).v = i then 1 else 0) := N.graph.netOutflow_single j i
        simp [B, p, hi, this]
    rw [Finset.sum_congr rfl fun i _ => h3 i]
    simp [mul_sub, Finset.sum_sub_distrib]
  have h4 : c j = h (N.graph.edge j).u - h (N.graph.edge j).v := rfl
  linarith

end PipeNetwork

/-! ### The pressure -/

/-- **The pressure limits hold** for the heads `H`: at every node with a lower limit the pressure
head `H i − z i` is at least that limit, and at every node with an upper limit at most that. -/
def PressureLimits.Holds {n : ℕ} (P : PressureLimits n) (H : Fin n → ℝ) : Prop :=
  ∀ i, (∀ p, P.low i = some p → (p : ℝ) ≤ H i - P.elevation i) ∧
    ∀ p, P.high i = some p → H i - P.elevation i ≤ p

/-- Limits kept with a margin hold for all heads within that margin. -/
theorem PressureLimits.holds_of_nodeOk {n : ℕ} {P : PressureLimits n} {H : Fin n → ℚ}
    {margin : ℚ} (h : ∀ i, P.nodeOk H margin i = true) {H' : Fin n → ℝ}
    (hd : ∀ i, |(H i : ℝ) - H' i| ≤ margin) : P.Holds H' := by
  intro i
  have hi := h i
  have h1 := abs_le.1 (hd i)
  simp only [nodeOk, Bool.and_eq_true] at hi
  constructor
  · intro p hp
    have h2 := hi.1
    rw [hp] at h2
    have h3 : ((p + margin : ℚ) : ℝ) ≤ ((H i - P.elevation i : ℚ) : ℝ) := by
      exact_mod_cast of_decide_eq_true h2
    push_cast at h3
    linarith
  · intro p hp
    have h2 := hi.2
    rw [hp] at h2
    have h3 : ((H i - P.elevation i + margin : ℚ) : ℝ) ≤ ((p : ℚ) : ℝ) := by
      exact_mod_cast of_decide_eq_true h2
    push_cast at h3
    linarith

namespace PipeNetworkQ

variable {n : ℕ} {N : PipeNetworkQ n}

/-- The checker counts the junctions as the model does. -/
theorem junctions_eq (h : ∀ j, 0 < N.resistance j) : (N.toNet h).junctions = N.junctions := by
  unfold PipeNetwork.junctions junctions
  simp only [Finset.card, Finset.filter, Fin.univ_def, List.countP_eq_length_filter, toNet]
  refine congrArg List.length (List.filter_congr fun i _ => ?_)
  cases hi : N.reservoir i <;> simp [hi]

/-- **The link check is sound**: every node is linked to a reservoir. -/
theorem fed_of_fedB (h : ∀ j, 0 < N.resistance j) {rank feed : Array ℕ}
    (hB : N.fedB N.graph.edges.toArray rank feed = true) : (N.toNet h).Fed := by
  simp only [fedB, List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true] at hB
  have key : ∀ k : ℕ, ∀ i : Fin n, rank.getD i 0 = k →
      ∃ s, N.reservoir s = true ∧ N.graph.Reach s i := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro i hk
      rcases hB i with hr | hf
      · exact ⟨i, hr, .refl⟩
      · split at hf
        · next e heq =>
          have hmem : e ∈ N.graph.edges := by
            simpa using Array.mem_of_getElem? heq
          simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hf
          rcases hf with ⟨rfl, hlt⟩ | ⟨rfl, hlt⟩
          · obtain ⟨s, hs, hreach⟩ := ih _ (hk ▸ hlt) e.v rfl
            exact ⟨s, hs, hreach.tail ⟨e, hmem, Or.inr ⟨rfl, rfl⟩⟩⟩
          · obtain ⟨s, hs, hreach⟩ := ih _ (hk ▸ hlt) e.u rfl
            exact ⟨s, hs, hreach.tail ⟨e, hmem, Or.inl ⟨rfl, rfl⟩⟩⟩
        · exact absurd hf (by simp)
  exact fun i => key _ i rfl

/-- **The pressure check is sound.** For a state that balances exactly and meets the law's energy
equation within `tol` on every pipe, a yes of `pressureB` proves that the network has exactly one
exact steady state (over `ℝ`), and that the pressure limits hold in it, not only in the certified
state. -/
theorem State.pressure_of_pressureB (S : N.State) (h : ∀ j, 0 < N.resistance j) {L : HeadLossLaw}
    {tol : ℚ} (hb : (S.toState h).Balanced)
    (he : ∀ j, |((S.toState h).drop j : ℝ) - L.loss (N.resistance j) (S.flow j)| ≤ tol)
    {P : PressureLimits n} {rank feed : Array ℕ} (hP : S.pressureB tol P rank feed = true) :
    ∃ Q H, (N.toNet h).SteadyState L Q H ∧ P.Holds H ∧ P.Holds (fun i => S.head i) ∧
      (∀ i, |(S.head i : ℝ) - H i| ≤ N.junctions * tol) ∧
      ∀ Q' H', (N.toNet h).SteadyState L Q' H' → Q' = Q ∧ H' = H := by
  simp only [pressureB, Bool.and_eq_true, decide_eq_true_eq] at hP
  obtain ⟨⟨⟨h0, hF⟩, _⟩, hN⟩ := hP
  have hF := fed_of_fedB h hF
  have h0' : (0 : ℝ) ≤ tol := by exact_mod_cast h0
  have hN : ∀ i, P.nodeOk S.head (N.junctions * tol) i = true := by
    simpa [List.all_eq_true] using hN
  have hc : ∀ i, (N.toNet h).reservoir i = false →
      (N.toNet h).graph.netOutflow (fun j => (S.flow j : ℝ)) i =
        -((N.toNet h).demand i : ℝ) := by
    intro i hi
    have h1 : (((N.toNet h).graph.netOutflow (S.toState h).flow i : ℚ) : ℝ) =
        ((-(N.toNet h).demand i : ℚ) : ℝ) := by rw [hb.1 i hi]
    rw [Rat.cast_neg] at h1
    rw [← h1]
    simp only [FinGraph.netOutflow, Rat.cast_sum, Rat.cast_sub]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1 <;> split_ifs <;> simp [toState]
  obtain ⟨Q, H, hS⟩ := (N.toNet h).exists_steadyState L hc
  have hd (i) : |(S.head i : ℝ) - H i| ≤ N.junctions * tol := by
    rw [← junctions_eq h]
    refine hS.head_dist_le hF h0' (H' := fun i => (S.head i : ℝ)) hc ?_ ?_ i
    · intro i hi; exact_mod_cast hb.2 i hi
    · intro j
      have := he j
      simpa [PipeNetwork.State.drop, toState, toNet] using this
  refine ⟨Q, H, hS, P.holds_of_nodeOk hN fun i => by simpa using hd i,
    P.holds_of_nodeOk hN fun i => ?_, hd, fun Q' H' h' => hS.unique hF h'⟩
  have : (0 : ℝ) ≤ N.junctions * tol := by positivity
  simpa using this

end PipeNetworkQ

end Englib
