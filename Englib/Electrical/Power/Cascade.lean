/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Electrical.Power.Cascade.Defs
public import Englib.Electrical.Power.DCPowerFlow

/-!
# Cascading outages of a power grid

When a line of a grid is lost, its power moves to the other lines; one of them may go over its
limit, its protection trips it, and the power moves again. A blackout can grow this way from one
outage. This module follows such a cascade in the DC model (`DCGrid`), stage by stage: in each
stage, the lines out of service are those lost at the start and every line that was over its
limit in an earlier stage; the injections may be reduced (load shed, generation cut) by the
operator or by automatic schemes; and the slack bus takes the balance within a range. The
cascade stops at a stage where no line in service is over its limit.

## Main definitions

* `DCGrid.State.flowOut`, `DCGrid.State.ValidOut`: power flow with some lines out of service.
* `DCGrid.Cascade`: the stages of a cascade, from the lines lost to a stable stage.
* The check `DCGrid.cascadeBQ` (in `Defs`).

## Main statements

* `DCGrid.State.ValidOut.flow_unique`: **with the same lines out and the same injections, the
  flows are the same**, whatever angles solve the power flow (an island without the slack may
  turn by any angle; its flows do not change). So which lines trip is decided by the grid, the
  lines out and the injections, not by the program that solved the power flow.
* `DCGrid.cascade_of_cascadeBQ`: the check is sound: a cascade from the lines `init` out that
  stops, within the slack range, with at most `maxShed` of load shed.
* `DCGrid.Cascade.stable`: in the last stage, every line in service is within its limit.

## Implementation notes

The model is the DC power flow: no losses, voltages at `1` p.u., no reactive power. Protection
is a rule here: a line over its limit at the end of a stage is out in the next one, all at once;
real protection has delays and thermal margins, and a cited setting replaces the limit. The load
shed and generation cut of each stage are the certificate's (an operator's plan or an automatic
scheme), checked only to reduce injections; the claim is that with them the cascade stops.

## Tags

power grid, cascading failure, blackout, contingency, protection, load shedding, DC power flow

## Summary

- Contents: cascading outages of a power grid in the DC model, stage by stage
- Results: **the flows of a stage are unique**, so the lines that trip are the grid's; a checked
  cascade **stops within the limits, with a bounded load shed**

## Field

ANZSRC 2020 `400805`
-/

@[expose] public section

open Finset

namespace Englib

namespace DCGrid

variable {n : ℕ} {G : DCGrid n ℚ}

namespace State

/-- The flow on line `j` with the lines `out` out of service: `0` on those. -/
def flowOut (S : G.State) (out : Fin G.graph.numEdges → Bool) (j : Fin G.graph.numEdges) : ℚ :=
  if out j then 0 else S.flow j

/-- A power flow with the lines `out` out of service and injections `P`: slack angle `0` and
Kirchhoff's law at every other bus. -/
def ValidOut (S : G.State) (out : Fin G.graph.numEdges → Bool) (P : Fin n → ℚ) : Prop :=
  S.angle G.slack = 0 ∧ ∀ i, i ≠ G.slack → G.graph.netOutflow (S.flowOut out) i = P i

/-- **The flows are unique**: two power flows with the same lines out and the same injections
have the same flow on every line in service. (The difference of the two carries no injection
but at the slack, where its angle is `0`, so `Σ b (Δθ u − Δθ v)² = 0` over the lines in
service.) -/
theorem ValidOut.flow_unique {S S' : G.State} {out : Fin G.graph.numEdges → Bool}
    {P : Fin n → ℚ} (h : S.ValidOut out P) (h' : S'.ValidOut out P) (j : Fin G.graph.numEdges)
    (hj : out j = false) : S.flow j = S'.flow j := by
  set d : Fin n → ℚ := fun i => S.angle i - S'.angle i
  set q : Fin G.graph.numEdges → ℚ := fun k => S.flowOut out k - S'.flowOut out k
  have hq : ∀ i, i ≠ G.slack → G.graph.netOutflow q i = 0 := by
    intro i hi
    have e : G.graph.netOutflow q i =
        G.graph.netOutflow (S.flowOut out) i - G.graph.netOutflow (S'.flowOut out) i := by
      simp only [q, FinGraph.netOutflow, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs <;> ring
    rw [e, h.2 i hi, h'.2 i hi, sub_self]
  have h0 : ∑ i, d i * G.graph.netOutflow q i = 0 :=
    Finset.sum_eq_zero fun i _ => by
      by_cases hi : i = G.slack
      · simp [d, hi, h.1, h'.1]
      · rw [hq i hi, mul_zero]
  rw [G.graph.sum_mul_netOutflow] at h0
  -- each term is `b (Δθ u − Δθ v)²` on a line in service, `0` on one out
  have term (k : Fin G.graph.numEdges) : q k * (d (G.graph.edge k).u - d (G.graph.edge k).v) =
      if out k then 0 else
        G.susceptance k * (d (G.graph.edge k).u - d (G.graph.edge k).v) ^ 2 := by
    simp only [q, flowOut, flow, d]
    split_ifs <;> ring
  have hnn (k : Fin G.graph.numEdges) :
      0 ≤ q k * (d (G.graph.edge k).u - d (G.graph.edge k).v) := by
    rw [term k]
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (G.susceptance_pos k).le (sq_nonneg _)
  have hz := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hnn k).1 h0 j (Finset.mem_univ j)
  rw [term j, hj] at hz
  simp only [Bool.false_eq_true, ↓reduceIte] at hz
  have hd : d (G.graph.edge j).u - d (G.graph.edge j).v = 0 := by
    rcases mul_eq_zero.1 hz with hb | hs
    · exact absurd hb (G.susceptance_pos j).ne'
    · exact pow_eq_zero_iff (two_ne_zero) |>.1 hs
  simp only [flow, d] at hd ⊢
  have : S.angle (G.graph.edge j).u - S.angle (G.graph.edge j).v =
      S'.angle (G.graph.edge j).u - S'.angle (G.graph.edge j).v := by linarith
  rw [this]

end State

namespace Stage

/-- The checker's flows, read from the array of lines, are the model's. -/
theorem flowQ_edges (t : Stage G) : t.flowQ G.graph.edges.toArray = t.S.flowOut t.out := by
  funext j
  simp only [flowQ, State.flowOut, State.flowFastQ_eq, State.flowFast_eq]

/-- A stage that passes `okBQ` is a power flow with its lines out and its injections, the
injections only reduced and the slack's injection in `[smin, smax]`. -/
theorem okBQ_spec {smin smax : ℚ} {t : Stage G} (h : okBQ G.graph.edges.toArray smin smax t) :
    t.S.ValidOut t.out t.P ∧
      (∀ i, i ≠ G.slack → (0 ≤ t.P i ∧ t.P i ≤ G.injection i) ∨
        (G.injection i ≤ t.P i ∧ t.P i ≤ 0)) ∧
      smin ≤ G.graph.netOutflow (t.S.flowOut t.out) G.slack ∧
      G.graph.netOutflow (t.S.flowOut t.out) G.slack ≤ smax := by
  simp only [okBQ, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h0, hk⟩, hr⟩, hlo, hhi⟩ := h
  have hs : t.slackQ G.graph.edges.toArray =
      G.graph.netOutflow (t.S.flowOut t.out) G.slack := by
    simp only [slackQ, FinGraph.outflowArrQ_eq, FinGraph.outflowArr_eq, flowQ_edges]
  rw [kclBQ_eq, kclB_iff, flowQ_edges] at hk
  refine ⟨⟨h0, hk⟩, fun i hi => ?_, hs ▸ hlo, hs ▸ hhi⟩
  simp only [reducedB, List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true,
    decide_eq_true_eq] at hr
  rcases hr i with (h1 | h1) | h1
  · exact absurd h1 hi
  · exact Or.inl h1
  · exact Or.inr h1

/-- The checker's trip rule in the model's terms. -/
theorem tripsQ_eq (t : Stage G) (j : Fin G.graph.numEdges) :
    t.tripsQ G.graph.edges.toArray j =
      (!t.out j && decide (G.limit j < |t.S.flowOut t.out j|)) := by
  simp only [tripsQ, flowQ_edges, Rat.abs_eq_abs]

end Stage

/-- **A cascade**: stages from the lines `init` out to a stable stage, each a power flow (its
injections only reduced, the slack's in `[smin, smax]`), each next one with the lines out of the
previous one and those over their limit in it, and at most `maxShed` of load shed at the end. -/
structure Cascade (G : DCGrid n ℚ) (init : Fin G.graph.numEdges → Bool)
    (smin smax maxShed : ℚ)
    (stages : List (Stage G)) : Prop where
  /-- The first stage has the lines `init` out. -/
  first : ∃ f ∈ stages.head?, ∀ j, f.out j = init j
  /-- Every stage is a power flow with its lines out and its injections. -/
  valid : ∀ t ∈ stages, t.S.ValidOut t.out t.P
  /-- The injections only come down. -/
  reduced : ∀ t ∈ stages, ∀ i, i ≠ G.slack →
    (0 ≤ t.P i ∧ t.P i ≤ G.injection i) ∨ (G.injection i ≤ t.P i ∧ t.P i ≤ 0)
  /-- The slack's injection stays in `[smin, smax]`. -/
  slack : ∀ t ∈ stages, smin ≤ G.graph.netOutflow (t.S.flowOut t.out) G.slack ∧
    G.graph.netOutflow (t.S.flowOut t.out) G.slack ≤ smax
  /-- Each next stage has the lines out of the previous one and those over their limit in it. -/
  next : ∀ p ∈ stages.zip stages.tail, ∀ j,
    p.2.out j = (p.1.out j || (!p.1.out j && decide (G.limit j < |p.1.S.flowOut p.1.out j|)))
  /-- The last stage is stable, with at most `maxShed` of load shed. -/
  last : ∃ l ∈ stages.getLast?,
    (∀ j, l.out j = false → |l.S.flowOut l.out j| ≤ G.limit j) ∧
    Stage.shedQ G l ≤ maxShed

/-- **The check is sound.** -/
theorem cascade_of_cascadeBQ {init : Fin G.graph.numEdges → Bool} {smin smax maxShed : ℚ}
    {stages : List (Stage G)} (h : cascadeBQ G init smin smax maxShed stages = true) :
    Cascade G init smin smax maxShed stages := by
  unfold cascadeBQ at h
  rcases hf : stages.head? with _ | f <;> rcases hl : stages.getLast? with _ | l <;>
    simp only [hf, hl, Bool.false_eq_true] at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨⟨f, by rw [hf]; rfl, h1⟩, fun t ht => (Stage.okBQ_spec (h2 t ht)).1,
    fun t ht => (Stage.okBQ_spec (h2 t ht)).2.1, fun t ht => (Stage.okBQ_spec (h2 t ht)).2.2,
    fun p hp j => ?_, ⟨l, by rw [hl]; rfl, fun j hj => ?_, h5⟩⟩
  · have := h3 p hp
    simp only [Stage.nextB, List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq] at this
    rw [this j, Stage.tripsQ_eq]
  · simp only [Stage.stableB, List.all_eq_true, List.mem_finRange, true_implies] at h4
    have := h4 j
    rw [Stage.tripsQ_eq, hj] at this
    simpa using this

/-- In the last stage of a cascade, every line in service is within its limit. -/
theorem Cascade.stable {init : Fin G.graph.numEdges → Bool} {smin smax maxShed : ℚ}
    {stages : List (Stage G)} (h : Cascade G init smin smax maxShed stages) :
    ∃ l ∈ stages.getLast?, ∀ j, l.out j = false → |l.S.flowOut l.out j| ≤ G.limit j :=
  let ⟨l, hl, hs, _⟩ := h.last
  ⟨l, hl, hs⟩

/-- In a cascade, a line out stays out. -/
theorem Cascade.out_mono {init : Fin G.graph.numEdges → Bool} {smin smax maxShed : ℚ}
    {stages : List (Stage G)} (h : Cascade G init smin smax maxShed stages)
    {p : Stage G × Stage G} (hp : p ∈ stages.zip stages.tail) {j : Fin G.graph.numEdges}
    (hj : p.1.out j = true) : p.2.out j = true := by
  rw [h.next p hp j, hj, Bool.true_or]

end DCGrid

end Englib
