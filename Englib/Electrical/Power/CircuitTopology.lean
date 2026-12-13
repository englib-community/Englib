/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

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

/-- An electrical network: `n` nodes. `src k`: node `k` is a source (a supply, a transformer, a
generator). Every other node is fed by one cable from node `par k`. `dev k`: node `k` is a
protective device. `isLoad k`: node `k` is a load, drawing at most `L k` amperes (design
current). `rating k`: the rating of the cable that feeds node `k` (A). `devRating k`: the rated
current of device `k` (A). -/
structure Net where
  /-- Number of nodes. -/
  n : ℕ
  /-- The node that feeds node `k` (for a node that is not a source). -/
  par : ℕ → ℕ
  /-- Node `k` is a source. -/
  src : ℕ → Bool
  /-- Node `k` is a protective device. -/
  dev : ℕ → Bool
  /-- Node `k` is a load. -/
  isLoad : ℕ → Bool
  /-- The design current drawn at node `k` (A; 0 if it draws none). -/
  L : ℕ → ℚ
  /-- The current rating of the cable that feeds node `k` (A). -/
  rating : ℕ → ℚ
  /-- The rated current of device `k` (A). -/
  devRating : ℕ → ℚ

namespace Net

variable (N : Net)

/-- **The shape check**: every node that is not a source is fed from a node numbered before it,
and node 0 is a source. Then the cables form a forest: no loop. -/
def radialOk : Bool :=
  (List.range N.n).all fun k => N.src k || decide (N.par k < k)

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
  N.L k + ∑ c ∈ (N.children k).attach, flow c.1
termination_by N.n - k
decreasing_by
  have h := c.2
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

/-- The nearest protective device upstream of node `k`: follow the cables towards the source
(at most `f` steps) and stop at the first device; `none` if a source comes first. -/
def guardAux : ℕ → ℕ → Option ℕ
  | 0, _ => none
  | f + 1, k => if N.src k then none else if N.dev (N.par k) then some (N.par k)
      else guardAux f (N.par k)

/-- The nearest protective device upstream of the cable that feeds node `k` (`none` if there is
none between it and the source). -/
def guard (k : ℕ) : Option ℕ := N.guardAux N.n k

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

/-- The cables as a graph on the nodes, keeping only those whose two ends pass `keep`. -/
def graph (N : Net) (keep : ℕ → Bool) : FinGraph N.n :=
  ⟨(List.finRange N.n).filterMap fun (k : Fin N.n) =>
    if N.src k.1 = false ∧ keep k.1 = true ∧ keep (N.par k.1) = true then
      if h : N.par k.1 < N.n then Edge.mk? ⟨N.par k.1, h⟩ k else none
    else none⟩

/-- The network without its protective devices (every cable that touches one is cut). -/
def cut (N : Net) : FinGraph N.n := N.graph fun k => !N.dev k

/-- **The graph checks**: every load is reached from some source; and once the protective
devices are taken out, no load is reached from any source. -/
def graphOk (N : Net) : Bool :=
  (List.finRange N.n).all fun l => !N.isLoad l ||
    ((List.finRange N.n).any fun s => N.src s && (N.graph fun _ => true).reachClosure s l) &&
    ((List.finRange N.n).all fun s => !N.src s || !N.cut.reachClosure s l)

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
