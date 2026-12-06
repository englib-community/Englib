/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Data.Rat.Cast.Order

/-!
# Fault trees: bounds on the probability of failure

A fault tree says how a system fails: the top event happens when some combination of basic
events happens (a pump stops, a valve sticks). An **AND** gate needs both inputs to happen, an
**OR** gate needs at least one. Each basic event has a probability known only within a range.

This module computes, with fractions, a range for the probability of every gate, and proves it
right for every probability model that fits the data:

* When the two inputs of a gate share no basic event and the basic events are independent, the
  gate uses the product rule: `P(A and B) = P(A) P(B)`, `P(A or B) = 1 − (1 − P(A))(1 − P(B))`.
* Otherwise the gate uses bounds that hold whatever the dependence (Fréchet bounds):
  `max(0, P(A) + P(B) − 1) ≤ P(A and B) ≤ min(P(A), P(B))` and
  `max(P(A), P(B)) ≤ P(A or B) ≤ min(1, P(A) + P(B))`.

With `indep := false`, every gate uses the second rule, and no independence is assumed: the
bounds then also hold with common-cause failures.

## Main definitions

* `FaultTree`: basic events, AND and OR gates. `FaultTree.event`: the set where it happens.
* `FaultTree.bounds`: the computed range of its probability.

## Main statements

* `FaultTree.bounds_spec`: **the probability of the top event is within the computed range**.
-/

open MeasureTheory ProbabilityTheory

namespace Englib

/-- A fault tree over basic events numbered `0, 1, …`. -/
inductive FaultTree where
  /-- Basic event number `i`. -/
  | basic (i : ℕ)
  /-- Both inputs happen. -/
  | and (a b : FaultTree)
  /-- At least one input happens. -/
  | or (a b : FaultTree)
  deriving Repr, Inhabited

namespace FaultTree

/-- The basic events a tree uses. -/
def leaves : FaultTree → List ℕ
  | basic i => [i]
  | and a b => leaves a ++ leaves b
  | or a b => leaves a ++ leaves b

/-- The two trees share no basic event. -/
def disjointLeaves (a b : FaultTree) : Bool := (leaves a).all fun i => !(leaves b).contains i

/-- Range for `P(A and B)` from ranges of `P(A)`, `P(B)`; `ind`: the product rule applies. -/
def andB (ind : Bool) (A B : ℚ × ℚ) : ℚ × ℚ :=
  if ind then (max 0 A.1 * max 0 B.1, min 1 A.2 * min 1 B.2)
  else (max 0 (A.1 + B.1 - 1), min A.2 B.2)

/-- Range for `P(A or B)` from ranges of `P(A)`, `P(B)`; `ind`: the product rule applies. -/
def orB (ind : Bool) (A B : ℚ × ℚ) : ℚ × ℚ :=
  if ind then (1 - (1 - max 0 A.1) * (1 - max 0 B.1), 1 - (1 - min 1 A.2) * (1 - min 1 B.2))
  else (max A.1 B.1, min 1 (A.2 + B.2))

/-- The computed range of the probability. `p i` is the range of basic event `i`. With
`indep = true`, gates whose inputs share no basic event use the product rule. -/
def bounds (indep : Bool) (p : ℕ → ℚ × ℚ) : FaultTree → ℚ × ℚ
  | basic i => p i
  | and a b => andB (indep && disjointLeaves a b) (bounds indep p a) (bounds indep p b)
  | or a b => orB (indep && disjointLeaves a b) (bounds indep p a) (bounds indep p b)

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The set of outcomes where the tree's event happens, given the basic events `E`. -/
def event (E : ℕ → Set Ω) : FaultTree → Set Ω
  | basic i => E i
  | and a b => event E a ∩ event E b
  | or a b => event E a ∪ event E b

lemma measurable_event {E : ℕ → Set Ω} (hE : ∀ i, MeasurableSet (E i)) :
    ∀ t : FaultTree, MeasurableSet (event E t)
  | basic i => hE i
  | and a b => (measurable_event hE a).inter (measurable_event hE b)
  | or a b => (measurable_event hE a).union (measurable_event hE b)

omit [MeasurableSpace Ω] in
/-- The event is measurable for the σ-algebra made by the basic events in any set `S` that holds
the tree's leaves. -/
lemma measurable_event_gen (E : ℕ → Set Ω) :
    ∀ (t : FaultTree) (S : Set ℕ), (∀ i ∈ leaves t, i ∈ S) →
      MeasurableSet[MeasurableSpace.generateFrom { s | ∃ n ∈ S, E n = s }] (event E t)
  | basic i, S, h => MeasurableSpace.measurableSet_generateFrom ⟨i, h i (by simp [leaves]), rfl⟩
  | and a b, S, h =>
    (measurable_event_gen E a S fun i hi => h i (by simp [leaves, hi])).inter
      (measurable_event_gen E b S fun i hi => h i (by simp [leaves, hi]))
  | or a b, S, h =>
    (measurable_event_gen E a S fun i hi => h i (by simp [leaves, hi])).union
      (measurable_event_gen E b S fun i hi => h i (by simp [leaves, hi]))

variable {μ : Measure Ω} [IsProbabilityMeasure μ]

lemma real_le_one (s : Set Ω) : μ.real s ≤ 1 := by
  simp

omit [IsProbabilityMeasure μ] in
/-- With independent basic events, trees that share none have independent events. -/
lemma indep_inter {E : ℕ → Set Ω} (hE : ∀ i, MeasurableSet (E i)) (hI : iIndepSet E μ)
    {a b : FaultTree} (hd : disjointLeaves a b = true) :
    μ.real (event E a ∩ event E b) = μ.real (event E a) * μ.real (event E b) := by
  have hST : Disjoint { i | i ∈ leaves a } { i | i ∈ leaves b } := by
    rw [Set.disjoint_left]
    intro i ha hb
    have := List.all_eq_true.1 hd i ha
    simp only [List.contains_eq_mem, Bool.not_eq_eq_eq_not, Bool.not_true,
      decide_eq_false_iff_not] at this
    exact this hb
  have hind := hI.indep_generateFrom_of_disjoint hE _ _ hST
  rw [Indep_iff] at hind
  have := hind _ _ (measurable_event_gen E a _ fun i hi => hi)
    (measurable_event_gen E b _ fun i hi => hi)
  simp only [Measure.real, this, ENNReal.toReal_mul]

/-- **The probability of the tree's event is within the computed range**, and between 0 and 1.
Hypotheses: `μ` is a probability, the basic events are measurable with probabilities in their
ranges, and, if `indep = true`, they are independent. -/
theorem bounds_spec {E : ℕ → Set Ω} (hE : ∀ i, MeasurableSet (E i)) {indep : Bool}
    (hI : indep = true → iIndepSet E μ) {p : ℕ → ℚ × ℚ}
    (hp : ∀ i, ((p i).1 : ℝ) ≤ μ.real (E i) ∧ μ.real (E i) ≤ (p i).2) :
    ∀ t : FaultTree, ((bounds indep p t).1 : ℝ) ≤ μ.real (event E t) ∧
      μ.real (event E t) ≤ (bounds indep p t).2
  | basic i => hp i
  | and a b => by
    obtain ⟨ha1, ha2⟩ := bounds_spec hE hI hp a
    obtain ⟨hb1, hb2⟩ := bounds_spec hE hI hp b
    set A := μ.real (event E a)
    set B := μ.real (event E b)
    have a0 : 0 ≤ A := measureReal_nonneg
    have b0 : 0 ≤ B := measureReal_nonneg
    have a1 : A ≤ 1 := real_le_one _
    have b1 : B ≤ 1 := real_le_one _
    simp only [bounds, event, andB]
    split_ifs with h
    · obtain ⟨hi, hd⟩ := Bool.and_eq_true_iff.1 h
      rw [indep_inter hE (hI hi) hd]
      push_cast
      have l1 : max 0 ((bounds indep p a).1 : ℝ) ≤ A := max_le a0 ha1
      have l2 : max 0 ((bounds indep p b).1 : ℝ) ≤ B := max_le b0 hb1
      have u1 : A ≤ min 1 ((bounds indep p a).2 : ℝ) := le_min a1 ha2
      have u2 : B ≤ min 1 ((bounds indep p b).2 : ℝ) := le_min b1 hb2
      exact ⟨mul_le_mul l1 l2 (le_max_left _ _) a0, mul_le_mul u1 u2 b0 (a0.trans u1)⟩
    · have hu := measureReal_union_add_inter (μ := μ) (s := event E a)
        (measurable_event hE b)
      have hU := real_le_one (μ := μ) (event E a ∪ event E b)
      have h1 : μ.real (event E a ∩ event E b) ≤ A :=
        measureReal_mono Set.inter_subset_left
      have h2 : μ.real (event E a ∩ event E b) ≤ B :=
        measureReal_mono Set.inter_subset_right
      have h0 : 0 ≤ μ.real (event E a ∩ event E b) := measureReal_nonneg
      push_cast
      refine ⟨max_le h0 (by linarith), le_min (h1.trans ha2) (h2.trans hb2)⟩
  | or a b => by
    obtain ⟨ha1, ha2⟩ := bounds_spec hE hI hp a
    obtain ⟨hb1, hb2⟩ := bounds_spec hE hI hp b
    set A := μ.real (event E a)
    set B := μ.real (event E b)
    have a0 : 0 ≤ A := measureReal_nonneg
    have b0 : 0 ≤ B := measureReal_nonneg
    have a1 : A ≤ 1 := real_le_one _
    have b1 : B ≤ 1 := real_le_one _
    have hu := measureReal_union_add_inter (μ := μ) (s := event E a) (measurable_event hE b)
    simp only [bounds, event, orB]
    split_ifs with h
    · obtain ⟨hi, hd⟩ := Bool.and_eq_true_iff.1 h
      have hm := indep_inter hE (hI hi) hd
      have e : μ.real (event E a ∪ event E b) = 1 - (1 - A) * (1 - B) := by
        rw [hm] at hu; linarith
      rw [e]
      push_cast
      have l1 : max 0 ((bounds indep p a).1 : ℝ) ≤ A := max_le a0 ha1
      have l2 : max 0 ((bounds indep p b).1 : ℝ) ≤ B := max_le b0 hb1
      have u1 : A ≤ min 1 ((bounds indep p a).2 : ℝ) := le_min a1 ha2
      have u2 : B ≤ min 1 ((bounds indep p b).2 : ℝ) := le_min b1 hb2
      have m1 : min 1 ((bounds indep p a).2 : ℝ) ≤ 1 := min_le_left _ _
      have m2 : min 1 ((bounds indep p b).2 : ℝ) ≤ 1 := min_le_left _ _
      constructor
      · have := mul_le_mul (by linarith : 1 - A ≤ 1 - max 0 ((bounds indep p a).1 : ℝ))
          (by linarith : 1 - B ≤ 1 - max 0 ((bounds indep p b).1 : ℝ)) (by linarith)
          (by linarith)
        linarith
      · have := mul_le_mul (by linarith : 1 - min 1 ((bounds indep p a).2 : ℝ) ≤ 1 - A)
          (by linarith : 1 - min 1 ((bounds indep p b).2 : ℝ) ≤ 1 - B) (by linarith)
          (by linarith)
        linarith
    · have hU := measureReal_union_le (μ := μ) (event E a) (event E b)
      have hU1 := real_le_one (μ := μ) (event E a ∪ event E b)
      have h1 : A ≤ μ.real (event E a ∪ event E b) := measureReal_mono Set.subset_union_left
      have h2 : B ≤ μ.real (event E a ∪ event E b) := measureReal_mono Set.subset_union_right
      push_cast
      exact ⟨max_le (ha1.trans h1) (hb1.trans h2), le_min hU1 (by linarith)⟩

end FaultTree

end Englib
