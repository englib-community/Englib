/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Electrical.Power.CircuitTopology.Defs
public import Englib.Core.Graph
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Data.Rat.BigOperators
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.Linarith

/-!
# The shape of an electrical network: fed, protected, no loops

An electrical one-line diagram (or a wiring diagram) as a graph: nodes are sources, buses,
protective devices (breakers, fuses) and loads; each cable feeds one node from another. Three
checks an engineer makes before sizing anything:

* every load is **fed** from a source;
* every load is **protected**: every route from a source to the load passes through a
  protective device;
* the network is **radial**: no unintended loop. Then the current in each cable is set by the
  loads it feeds, and is at most their sum.

The model: nodes `0, …, n − 1`. A node that is not a source is fed by one cable from the node
`par k`, numbered before it. So the cables form a forest with the sources at the roots. A
network with a loop cannot be numbered so (the reader refuses it, naming a cable in the loop).

Currents may be numbers or phasors (any normed group: real numbers, complex numbers): the bound
`‖I‖ ≤ flow` holds for alternating currents with any phase angles, because the size of a sum
is at most the sum of the sizes.

## Main definitions

* `Topo.Net`, `Net.radialOk`, `Net.children`, `Net.KCL`: the network, its shape check, and
  Kirchhoff's current law at every node.
* `Net.flow`: the sum of the design currents of the loads a cable feeds.
* `Net.graph`, `Net.cut`: the network as a graph, and the same graph without the protective
  devices.

## Main statements

* `Net.current_le`: **in a radial network, the current in each cable is at most the sum of the
  design currents of the loads it feeds**, whatever their phase angles.
* `Net.within_ratings`: with the rating checks, every cable carries at most its rating, every
  protective device carries at most its rating, and the nearest device upstream of each cable
  is rated no higher than the cable (`Net.guardAux_spec`: it is a device, upstream).
* `Net.fed`, `Net.protection`: the graph checks.

## Implementation notes

The rule "design current ≤ device rating ≤ rating of every cable it protects" is a common
coordination rule. It is checked here only as arithmetic: no standard is transcribed, and the
overload and short-circuit behaviour of the devices is not modelled. Loops that are meant to
be there (ring mains, meshed networks) are not covered.

## Tags

one-line diagram, radial network, protection, Kirchhoff, cable rating

## Summary

- Contents: one-line diagrams: fed, protected, no loops
- Results: **every load fed and behind a breaker or fuse**; **in a radial network each cable carries
  at most the sum of the loads it feeds**, for any phase angles; every cable rated at least the
  nearest device upstream

## Field

ANZSRC 2020 `400805`
-/

@[expose] public section

namespace Englib

namespace Topo

namespace Net

variable (N : Net)

/-- The nodes fed directly from node `k`. -/
def children (k : ℕ) : Finset ℕ :=
  (Finset.range N.n).filter fun c => k < c ∧ N.par c = k ∧ N.src c = false

/-- **Kirchhoff's current law** at every node that is not a source, for currents `I` (in a
normed group: real or complex amperes): the current coming in through the cable that feeds
node `k` equals the current drawn there, `load k`, plus the currents going on to the nodes it
feeds. -/
def KCL {E : Type*} [NormedAddCommGroup E] (load I : ℕ → E) : Prop :=
  ∀ k < N.n, N.src k = false → I k = load k + ∑ c ∈ N.children k, I c

/-- The sum of the design currents of node `k` and of every node it feeds, directly or not: the
largest current the cable that feeds `k` can carry. -/
def flow (k : ℕ) : ℚ :=
  N.L k + ∑ c ∈ (N.children k).attach, flow c.val
termination_by N.n - k
decreasing_by
  have h := c.property
  simp only [children, Finset.mem_filter, Finset.mem_range] at h
  omega

lemma flow_eq (k : ℕ) : N.flow k = N.L k + ∑ c ∈ N.children k, N.flow c := by
  rw [flow, Finset.sum_attach (N.children k) (fun c => N.flow c)]

variable {N}

/-- **In a radial network, the current in each cable is at most the sum of the design currents
of the loads it feeds**: if Kirchhoff's law holds and each node draws a current of size at most
its design current, then the cable that feeds node `k` carries a current of size at most
`flow k`, whatever the phase angles. -/
theorem current_le {E : Type*} [NormedAddCommGroup E] {load I : ℕ → E}
    (hI : N.KCL load I) (hL : ∀ k < N.n, ‖load k‖ ≤ N.L k) :
    ∀ k < N.n, N.src k = false → ‖I k‖ ≤ N.flow k := by
  intro k
  induction h : N.n - k using Nat.strong_induction_on generalizing k with
  | _ m ih =>
    intro hk hs
    rw [hI k hk hs, N.flow_eq k, Rat.cast_add, Rat.cast_sum]
    refine (norm_add_le _ _).trans (add_le_add (hL k hk) ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c hc => ?_)
    simp only [children, Finset.mem_filter, Finset.mem_range] at hc
    exact ih (N.n - c) (by omega) c rfl hc.1 hc.2.2.2

variable (N)

/-- **The rating checks**: every cable carries at most its rating (`flow ≤ rating`); every
protective device is rated at least the current through it; and every cable is rated at least
the nearest protective device upstream of it (so that device protects it). A cable with no
device between it and the source is protected by the supply, which is not checked here. -/
def ratingOk : Bool :=
  (List.range N.n).all fun k =>
    N.src k || (decide (N.flow k ≤ N.rating k) &&
      (!N.dev k || decide (N.flow k ≤ N.devRating k)) &&
      match N.guard k with
      | some d => decide (N.devRating d ≤ N.rating k)
      | none => true)

/-- `ratingOk` is `ratingOkWith` of `flow`. -/
theorem ratingOk_eq_with : N.ratingOk = N.ratingOkWith N.flow := rfl

/-- The nodes fed from `k` numbered `i` or more. -/
private theorem filter_children_succ {k i : ℕ} (hi : i ∉ N.children k) :
    (N.children k).filter (i ≤ ·) = (N.children k).filter (i + 1 ≤ ·) :=
  Finset.filter_congr fun c hc => by
    have : c ≠ i := fun h => hi (h ▸ hc)
    omega

/-- `flowPass` ends with each node's `flow`, when it starts from each node's design current plus
the flows of the nodes it feeds numbered `i` or more. -/
theorem flowPass_spec (i : ℕ) (acc : Array ℚ) (hi : i ≤ N.n) (hs : acc.size = N.n)
    (h : ∀ k < N.n, acc[k]?.getD 0 = N.L k + ∑ c ∈ (N.children k).filter (i ≤ ·), N.flow c) :
    ∀ k < N.n, (N.flowPass i acc)[k]?.getD 0 = N.flow k := by
  induction i generalizing acc with
  | zero =>
    intro k hk
    rw [flowPass, h k hk, N.flow_eq k]
    simp
  | succ i ih =>
    rw [flowPass]
    have hin : ∀ k, i ∈ N.children k ↔ N.par i = k ∧ N.src i = false ∧ k < i := by
      intro k
      simp only [children, Finset.mem_filter, Finset.mem_range]
      exact ⟨fun ⟨_, h2, h3, h4⟩ => ⟨h3, h4, h2⟩, fun ⟨h1, h2, h3⟩ => ⟨by omega, h3, h1, h2⟩⟩
    have hfi : acc[i]?.getD 0 = N.flow i := by
      rw [h i (by omega), N.flow_eq i]
      congr 1
      refine Finset.sum_congr (Finset.filter_true_of_mem fun c hc => ?_) fun _ _ => rfl
      simp only [children, Finset.mem_filter, Finset.mem_range] at hc
      omega
    refine ih _ (by omega) ?_ fun k hk => ?_
    · unfold flowStep; split <;> simp [hs]
    unfold flowStep
    split
    · next hc =>
      rw [Array.getElem?_modify]
      by_cases hk' : N.par i = k
      · have hm : i ∈ N.children k := (hin k).2 ⟨hk', hc.1, by omega⟩
        have hsplit : (N.children k).filter (i ≤ ·) =
            insert i ((N.children k).filter (i + 1 ≤ ·)) := by
          ext c
          simp only [Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨h1, h2⟩
            rcases Nat.eq_or_lt_of_le h2 with h3 | h3
            · exact Or.inl h3.symm
            · exact Or.inr ⟨h1, h3⟩
          · rintro (rfl | ⟨h1, h2⟩)
            · exact ⟨hm, le_rfl⟩
            · exact ⟨h1, by omega⟩
        have hk2 : k < acc.size := hs ▸ hk
        have hk3 := h k hk
        rw [Array.getElem?_eq_getElem hk2, Option.getD_some] at hk3
        simp only [hk', ↓reduceIte]
        rw [Array.getElem?_eq_getElem hk2, Option.map_some, Option.getD_some, hsplit,
          Finset.sum_insert (by simp), hfi, hk3]
        ring
      · simp only [hk', ↓reduceIte]
        rw [h k hk, N.filter_children_succ (i := i) fun hm => hk' ((hin k).1 hm).1]
    · next hc =>
      have hni : i ∉ N.children k := fun hm => by
        obtain ⟨h1, h2, h3⟩ := (hin k).1 hm
        exact hc ⟨h2, by omega⟩
      rw [h k hk, N.filter_children_succ (i := i) hni]

/-- **`flowArray` holds each node's `flow`.** -/
theorem flowArray_spec {k : ℕ} (hk : k < N.n) : N.flowArray[k]?.getD 0 = N.flow k := by
  refine N.flowPass_spec N.n _ le_rfl (by simp) (fun k hk => ?_) k hk
  rw [Finset.filter_false_of_mem fun c hc => ?_]
  · simp [hk]
  · simp only [children, Finset.mem_filter, Finset.mem_range] at hc
    omega

/-- The checker's `ratingOkQ` (over `ℚ`, in `Defs`, written by hand) is `ratingOk`. -/
theorem ratingOkQ_eq : N.ratingOkQ = N.ratingOk := by
  rw [ratingOk_eq_with, ratingOkQ]
  rw [Bool.eq_iff_iff]
  simp only [ratingOkWith, List.all_eq_true, List.mem_range]
  exact forall_congr' fun k => imp_congr_right fun hk => by simp only [N.flowArray_spec hk]

variable {N}

/-- What `guard` finds is a protective device, upstream: following the cables from `k` towards
the source, one or more steps. -/
theorem guardAux_spec {f k d : ℕ} (h : N.guardAux f k = some d) :
    N.dev d = true ∧ ∃ m, N.par^[m + 1] k = d := by
  induction f generalizing k with
  | zero => simp [guardAux] at h
  | succ f ih =>
    simp only [guardAux] at h
    split_ifs at h with h1 h2
    · cases h
      exact ⟨h2, 0, rfl⟩
    · obtain ⟨hd, m, hm⟩ := ih h
      exact ⟨hd, m + 1, by rw [Function.iterate_succ_apply]; exact hm⟩

/-- **Every cable and every protective device within its rating**: if the rating checks pass,
then for currents that obey Kirchhoff's law with each node drawing at most its design current,
the cable that feeds each node `k` carries at most its rating; if `k` is a protective device, it
carries at most its rated current; and the nearest device upstream of the cable, if any, is
rated no higher than the cable. -/
theorem within_ratings (hr : N.ratingOk = true) {E : Type*} [NormedAddCommGroup E]
    {load I : ℕ → E} (hI : N.KCL load I) (hL : ∀ k < N.n, ‖load k‖ ≤ N.L k) {k : ℕ}
    (hk : k < N.n) (hs : N.src k = false) :
    ‖I k‖ ≤ N.rating k ∧ (N.dev k = true → ‖I k‖ ≤ N.devRating k) ∧
      ∀ d, N.guard k = some d → (N.devRating d : ℝ) ≤ N.rating k := by
  have hb := current_le hI hL k hk hs
  have h := List.all_eq_true.1 hr k (List.mem_range.2 hk)
  simp only [hs, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true,
    Bool.not_eq_true'] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨hb.trans (by exact_mod_cast h1), fun hd => ?_, fun d hd => ?_⟩
  · rcases h2 with h2 | h2
    · simp [hd] at h2
    · exact hb.trans (by exact_mod_cast h2)
  · rw [hd] at h3
    simpa using (show (N.devRating d : ℝ) ≤ N.rating k by exact_mod_cast of_decide_eq_true h3)

/-- **Every load is fed**: if the graph checks pass, each load is joined to some source by a
chain of cables. -/
theorem fed (h : N.graphOk = true) {l : Fin N.n} (hl : N.isLoad l = true) :
    ∃ s : Fin N.n, N.src s = true ∧ (N.graph fun _ => true).Reach s l := by
  have := List.all_eq_true.1 h l (List.mem_finRange l)
  simp only [hl, Bool.not_true, Bool.false_or, Bool.and_eq_true, List.any_eq_true,
    List.mem_finRange, true_and] at this
  obtain ⟨s, hs⟩ := this.1
  exact ⟨s, hs.1, FinGraph.reachClosure_sound _ s l hs.2⟩

/-- **Every load is protected**: if the graph checks pass, then once the cables that touch a
protective device are cut, no load is joined to any source. So every chain of cables from a
source to a load passes through a protective device. -/
theorem protection (h : N.graphOk = true) {l s : Fin N.n} (hl : N.isLoad l = true)
    (hs : N.src s = true) : ¬ N.cut.Reach s l := by
  intro hr
  have := List.all_eq_true.1 h l (List.mem_finRange l)
  simp only [hl, Bool.not_true, Bool.false_or, Bool.and_eq_true, List.all_eq_true,
    List.mem_finRange, true_implies] at this
  have h2 := this.2 s
  simp only [hs, Bool.not_true, Bool.false_or, Bool.not_eq_true'] at h2
  rw [N.cut.reachClosure_complete hr] at h2
  exact absurd h2 (by decide)

end Net

end Topo

end Englib
