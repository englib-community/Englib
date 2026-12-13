/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Data.Rat.Cast.Order

/-!
# Fault trees: bounds on the probability of failure

A fault tree says how a system fails: the top event happens when some combination of basic
events happens (a pump stops, a valve sticks). An **AND** gate needs both inputs to happen, an
**OR** gate needs at least one, and a **vote** gate "at least `k` of" needs at least `k` of its
inputs (for example 2 of 3 sensors). Each basic event has a probability known only within a
range.

This module computes, with fractions, a range for the probability of every gate, and proves it
right for every probability model that fits the data:

* When the inputs of a gate share no basic event and the basic events are independent, the gate
  uses the product rule: `P(A and B) = P(A) P(B)`, `P(A or B) = 1 − (1 − P(A))(1 − P(B))`.
* Otherwise the gate uses bounds that hold whatever the dependence (Fréchet bounds):
  `max(0, P(A) + P(B) − 1) ≤ P(A and B) ≤ min(P(A), P(B))` and
  `max(P(A), P(B)) ≤ P(A or B) ≤ min(1, P(A) + P(B))`.
* A vote gate is taken one input at a time: "at least `k + 1` of `t, rest`" happens when `t`
  happens and at least `k` of `rest` do, or `t` does not happen and at least `k + 1` of `rest`
  do. The two cases cannot both happen, so their probabilities add; each case uses one of the
  two rules above.

With `indep := false`, every gate uses the second rule, and no independence is assumed: the
bounds then also hold with common-cause failures.

## Main definitions

* `FaultTree`, `FaultTree.Inputs`: basic events, AND, OR and vote gates.
* `FaultTree.event`: the set where the tree's event happens.
* `FaultTree.bounds`: the computed range of its probability.

## Main statements

* `FaultTree.mem_voteEv`: a vote gate's event is "at least `k` of the inputs happen".
* `FaultTree.bounds_spec`: **the probability of the top event is within the computed range**.

## Summary

- Contents: fault trees: AND and OR gates over basic events
- Results: **the top event's probability is within the computed range, for every probability model
  that fits the data**
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace Englib

mutual
/-- A fault tree over basic events numbered `0, 1, …`. -/
inductive FaultTree where
  /-- Basic event number `i`. -/
  | basic (i : ℕ)
  /-- Both inputs happen. -/
  | and (a b : FaultTree)
  /-- At least one input happens. -/
  | or (a b : FaultTree)
  /-- At least `k` of the inputs happen. -/
  | vote (k : ℕ) (ts : FaultTree.Inputs)

/-- The list of inputs of a vote gate. -/
inductive FaultTree.Inputs where
  /-- No input. -/
  | nil
  /-- One more input. -/
  | cons (t : FaultTree) (rest : FaultTree.Inputs)
end

instance : Inhabited FaultTree := ⟨.basic 0⟩

namespace FaultTree

mutual
/-- The basic events a tree uses. -/
def leaves : FaultTree → List ℕ
  | basic i => [i]
  | and a b => leaves a ++ leaves b
  | or a b => leaves a ++ leaves b
  | vote _ ts => leavesL ts

/-- The basic events a list of inputs uses. -/
def leavesL : Inputs → List ℕ
  | .nil => []
  | .cons t r => leaves t ++ leavesL r
end

/-- The two lists share no basic event. -/
def disjointL (l m : List ℕ) : Bool := l.all fun i => !m.contains i

/-- Range for `P(A and B)` from ranges of `P(A)`, `P(B)`; `ind`: the product rule applies. -/
def andB (ind : Bool) (A B : ℚ × ℚ) : ℚ × ℚ :=
  if ind then (max 0 A.1 * max 0 B.1, min 1 A.2 * min 1 B.2)
  else (max 0 (A.1 + B.1 - 1), min A.2 B.2)

/-- Range for `P(A or B)` from ranges of `P(A)`, `P(B)`; `ind`: the product rule applies. -/
def orB (ind : Bool) (A B : ℚ × ℚ) : ℚ × ℚ :=
  if ind then (1 - (1 - max 0 A.1) * (1 - max 0 B.1), 1 - (1 - min 1 A.2) * (1 - min 1 B.2))
  else (max A.1 B.1, min 1 (A.2 + B.2))

/-- One step of a vote gate: range for `P((T and X) or (not T and Y))` from ranges of `P(T)`,
`P(X)`, `P(Y)`, where `X` and `Y` are made from other inputs; `ind`: `T` is independent of
them. -/
def voteStep (ind : Bool) (T X Y : ℚ × ℚ) : ℚ × ℚ :=
  if ind then
    let p := max 0 T.1
    let q := min 1 T.2
    (min (p * X.1 + (1 - p) * Y.1) (q * X.1 + (1 - q) * Y.1),
      max (p * X.2 + (1 - p) * Y.2) (q * X.2 + (1 - q) * Y.2))
  else (max 0 (T.1 + X.1 - 1) + max 0 (Y.1 - T.2), min T.2 X.2 + min (1 - T.1) Y.2)

mutual
/-- The computed range of the probability. `p i` is the range of basic event `i`. With
`indep = true`, gates whose inputs share no basic event use the product rule. -/
def bounds (indep : Bool) (p : ℕ → ℚ × ℚ) : FaultTree → ℚ × ℚ
  | basic i => p i
  | and a b => andB (indep && disjointL (leaves a) (leaves b)) (bounds indep p a)
      (bounds indep p b)
  | or a b => orB (indep && disjointL (leaves a) (leaves b)) (bounds indep p a)
      (bounds indep p b)
  | vote k ts => voteB indep p k ts

/-- The computed range of "at least `k` of the inputs happen". -/
def voteB (indep : Bool) (p : ℕ → ℚ × ℚ) : ℕ → Inputs → ℚ × ℚ
  | 0, _ => (1, 1)
  | _ + 1, .nil => (0, 0)
  | k + 1, .cons t r => voteStep (indep && disjointL (leaves t) (leavesL r)) (bounds indep p t)
      (voteB indep p k r) (voteB indep p (k + 1) r)
end

variable {Ω : Type*} [MeasurableSpace Ω]

mutual
/-- The set of outcomes where the tree's event happens, given the basic events `E`. -/
def event (E : ℕ → Set Ω) : FaultTree → Set Ω
  | basic i => E i
  | and a b => event E a ∩ event E b
  | or a b => event E a ∪ event E b
  | vote k ts => voteEv E k ts

/-- The set where at least `k` of the inputs happen (built one input at a time). -/
def voteEv (E : ℕ → Set Ω) : ℕ → Inputs → Set Ω
  | 0, _ => Set.univ
  | _ + 1, .nil => ∅
  | k + 1, .cons t r => (event E t ∩ voteEv E k r) ∪ ((event E t)ᶜ ∩ voteEv E (k + 1) r)
end

open Classical in
/-- How many of the inputs happen at the outcome `ω`. -/
noncomputable def count (E : ℕ → Set Ω) (ω : Ω) : Inputs → ℕ
  | .nil => 0
  | .cons t r => (if ω ∈ event E t then 1 else 0) + count E ω r

omit [MeasurableSpace Ω] in
/-- **A vote gate's event is "at least `k` of the inputs happen".** -/
theorem mem_voteEv (E : ℕ → Set Ω) (ω : Ω) :
    ∀ (k : ℕ) (ts : Inputs), ω ∈ voteEv E k ts ↔ k ≤ count E ω ts
  | 0, _ => by simp [voteEv]
  | k + 1, .nil => by simp [voteEv, count]
  | k + 1, .cons t r => by
    have h1 := mem_voteEv E ω k r
    have h2 := mem_voteEv E ω (k + 1) r
    by_cases ht : ω ∈ event E t
    · simp only [voteEv, count, ht, ↓reduceIte, Set.mem_union, Set.mem_inter_iff,
        Set.mem_compl_iff, not_true_eq_false, false_and, or_false, true_and, h1]
      omega
    · simp only [voteEv, count, ht, ↓reduceIte, Set.mem_union, Set.mem_inter_iff,
        Set.mem_compl_iff, not_false_eq_true, false_and, true_and, false_or, h2]
      omega

mutual
lemma measurable_event {E : ℕ → Set Ω} (hE : ∀ i, MeasurableSet (E i)) :
    ∀ t : FaultTree, MeasurableSet (event E t)
  | basic i => hE i
  | and a b => (measurable_event hE a).inter (measurable_event hE b)
  | or a b => (measurable_event hE a).union (measurable_event hE b)
  | vote k ts => measurable_voteEv hE k ts

lemma measurable_voteEv {E : ℕ → Set Ω} (hE : ∀ i, MeasurableSet (E i)) :
    ∀ (k : ℕ) (ts : Inputs), MeasurableSet (voteEv E k ts)
  | 0, _ => by simp only [voteEv]; exact MeasurableSet.univ
  | _ + 1, .nil => by simp only [voteEv]; exact MeasurableSet.empty
  | k + 1, .cons t r =>
    ((measurable_event hE t).inter (measurable_voteEv hE k r)).union
      ((measurable_event hE t).compl.inter (measurable_voteEv hE (k + 1) r))
end

/-- The σ-algebra made by the basic events in `S`. -/
abbrev gen (E : ℕ → Set Ω) (S : Set ℕ) : MeasurableSpace Ω :=
  MeasurableSpace.generateFrom { s | ∃ n ∈ S, E n = s }

omit [MeasurableSpace Ω] in
mutual
/-- The event is measurable for the σ-algebra made by the basic events in any set `S` that holds
the tree's leaves. -/
lemma measurable_event_gen (E : ℕ → Set Ω) :
    ∀ (t : FaultTree) (S : Set ℕ), (∀ i ∈ leaves t, i ∈ S) → MeasurableSet[gen E S] (event E t)
  | basic i, S, h => MeasurableSpace.measurableSet_generateFrom ⟨i, h i (by simp [leaves]), rfl⟩
  | and a b, S, h =>
    (measurable_event_gen E a S fun i hi => h i (by simp [leaves, hi])).inter
      (measurable_event_gen E b S fun i hi => h i (by simp [leaves, hi]))
  | or a b, S, h =>
    (measurable_event_gen E a S fun i hi => h i (by simp [leaves, hi])).union
      (measurable_event_gen E b S fun i hi => h i (by simp [leaves, hi]))
  | vote k ts, S, h => measurable_voteEv_gen E k ts S fun i hi => h i (by simpa [leaves] using hi)

lemma measurable_voteEv_gen (E : ℕ → Set Ω) :
    ∀ (k : ℕ) (ts : Inputs) (S : Set ℕ), (∀ i ∈ leavesL ts, i ∈ S) →
      MeasurableSet[gen E S] (voteEv E k ts)
  | 0, _, _, _ => by simp only [voteEv]; exact @MeasurableSet.univ _ (gen E _)
  | _ + 1, .nil, _, _ => by simp only [voteEv]; exact @MeasurableSet.empty _ (gen E _)
  | k + 1, .cons t r, S, h =>
    have ht := measurable_event_gen E t S fun i hi => h i (by simp [leavesL, hi])
    have h1 := measurable_voteEv_gen E k r S fun i hi => h i (by simp [leavesL, hi])
    have h2 := measurable_voteEv_gen E (k + 1) r S fun i hi => h i (by simp [leavesL, hi])
    (ht.inter h1).union (ht.compl.inter h2)
end

variable {μ : Measure Ω} [IsProbabilityMeasure μ]

lemma real_le_one (s : Set Ω) : μ.real s ≤ 1 := by
  simp

omit [IsProbabilityMeasure μ] in
/-- With independent basic events, events made from basic events with no common one are
independent. -/
lemma indep_inter {E : ℕ → Set Ω} (hE : ∀ i, MeasurableSet (E i)) (hI : iIndepSet E μ)
    {l m : List ℕ} (hd : disjointL l m = true) {A B : Set Ω}
    (hA : MeasurableSet[gen E { i | i ∈ l }] A) (hB : MeasurableSet[gen E { i | i ∈ m }] B) :
    μ.real (A ∩ B) = μ.real A * μ.real B := by
  have hST : Disjoint { i | i ∈ l } { i | i ∈ m } := by
    rw [Set.disjoint_left]
    intro i ha hb
    have := List.all_eq_true.1 hd i ha
    simp only [List.contains_eq_mem, Bool.not_eq_eq_eq_not, Bool.not_true,
      decide_eq_false_iff_not] at this
    exact this hb
  have hind := hI.indep_generateFrom_of_disjoint hE _ _ hST
  rw [Indep_iff] at hind
  have := hind _ _ hA hB
  simp only [Measure.real, this, ENNReal.toReal_mul]

/-- The facts used at each gate: a probability, within its computed range. -/
structure InRange (P : ℚ × ℚ) (x : ℝ) : Prop where
  lo : (P.1 : ℝ) ≤ x
  hi : x ≤ P.2
  nonneg : 0 ≤ x
  le_one : x ≤ 1

/-- A value `t a + (1 − t) b` with `p ≤ t ≤ q` lies between its values at `p` and `q`. -/
lemma mix_between {p q t a b : ℝ} (hpt : p ≤ t) (htq : t ≤ q) :
    min (p * a + (1 - p) * b) (q * a + (1 - q) * b) ≤ t * a + (1 - t) * b ∧
      t * a + (1 - t) * b ≤ max (p * a + (1 - p) * b) (q * a + (1 - q) * b) := by
  -- `t a + (1 − t) b = b + t (a − b)` is monotone in `t`, one way or the other.
  rcases le_total a b with h | h
  · have h1 : q * a + (1 - q) * b ≤ t * a + (1 - t) * b := by nlinarith
    have h2 : t * a + (1 - t) * b ≤ p * a + (1 - p) * b := by nlinarith
    exact ⟨(min_le_right _ _).trans h1, h2.trans (le_max_left _ _)⟩
  · have h1 : p * a + (1 - p) * b ≤ t * a + (1 - t) * b := by nlinarith
    have h2 : t * a + (1 - t) * b ≤ q * a + (1 - q) * b := by nlinarith
    exact ⟨(min_le_left _ _).trans h1, h2.trans (le_max_right _ _)⟩

lemma voteStep_spec {ind : Bool} {T X Y : ℚ × ℚ} {t x y v : ℝ} (hT : InRange T t)
    (hX : InRange X x) (hY : InRange Y y)
    (hdep : ind = false → max 0 (t + x - 1) + max 0 (y - t) ≤ v ∧ v ≤ min t x + min (1 - t) y)
    (hind : ind = true → v = t * x + (1 - t) * y) :
    ((voteStep ind T X Y).1 : ℝ) ≤ v ∧ v ≤ (voteStep ind T X Y).2 := by
  cases ind with
  | false =>
    obtain ⟨h1, h2⟩ := hdep rfl
    simp only [voteStep, Bool.false_eq_true, ↓reduceIte]
    push_cast
    constructor
    · refine le_trans ?_ h1
      have := hT.lo; have := hT.hi; have := hX.lo; have := hY.lo
      gcongr
    · refine h2.trans ?_
      have := hT.lo; have := hT.hi; have := hX.hi; have := hY.hi
      gcongr
  | true =>
    rw [hind rfl]
    simp only [voteStep, ↓reduceIte]
    push_cast
    have hpt : max 0 (T.1 : ℝ) ≤ t := max_le hT.nonneg hT.lo
    have htq : t ≤ min 1 (T.2 : ℝ) := le_min hT.le_one hT.hi
    have lo1 : t * X.1 + (1 - t) * Y.1 ≤ t * x + (1 - t) * y := by
      have := hX.lo; have := hY.lo
      nlinarith [hT.nonneg, hT.le_one]
    have hi1 : t * x + (1 - t) * y ≤ t * X.2 + (1 - t) * Y.2 := by
      have := hX.hi; have := hY.hi
      nlinarith [hT.nonneg, hT.le_one]
    exact ⟨(mix_between hpt htq).1.trans lo1, hi1.trans (mix_between hpt htq).2⟩

lemma inRange_of {P : ℚ × ℚ} {s : Set Ω} (h : (P.1 : ℝ) ≤ μ.real s ∧ μ.real s ≤ P.2) :
    InRange P (μ.real s) :=
  ⟨h.1, h.2, measureReal_nonneg, real_le_one s⟩

mutual
/-- **The probability of the tree's event is within the computed range.** Hypotheses: `μ` is a
probability, the basic events are measurable with probabilities in their ranges, and, if
`indep = true`, they are independent. -/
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
      rw [indep_inter hE (hI hi) hd (measurable_event_gen E a _ fun i hi => hi)
        (measurable_event_gen E b _ fun i hi => hi)]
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
      have hm := indep_inter hE (hI hi) hd (measurable_event_gen E a _ fun i hi => hi)
        (measurable_event_gen E b _ fun i hi => hi)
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
  | vote k ts => voteB_spec hE hI hp k ts

/-- **The probability that at least `k` of the inputs happen is within the computed range.** -/
theorem voteB_spec {E : ℕ → Set Ω} (hE : ∀ i, MeasurableSet (E i)) {indep : Bool}
    (hI : indep = true → iIndepSet E μ) {p : ℕ → ℚ × ℚ}
    (hp : ∀ i, ((p i).1 : ℝ) ≤ μ.real (E i) ∧ μ.real (E i) ≤ (p i).2) :
    ∀ (k : ℕ) (ts : Inputs), ((voteB indep p k ts).1 : ℝ) ≤ μ.real (voteEv E k ts) ∧
      μ.real (voteEv E k ts) ≤ (voteB indep p k ts).2
  | 0, _ => by simp [voteB, voteEv]
  | _ + 1, .nil => by simp [voteB, voteEv]
  | k + 1, .cons t r => by
    have hT := inRange_of (μ := μ) (bounds_spec hE hI hp t)
    have hX := inRange_of (μ := μ) (voteB_spec hE hI hp k r)
    have hY := inRange_of (μ := μ) (voteB_spec hE hI hp (k + 1) r)
    simp only [voteB, voteEv]
    set T := event E t
    set X := voteEv E k r
    set Y := voteEv E (k + 1) r
    have mT := measurable_event hE t
    have mX := measurable_voteEv hE k r
    have mY := measurable_voteEv hE (k + 1) r
    -- The two cases cannot both happen, so their probabilities add.
    have hdisj : Disjoint (T ∩ X) (Tᶜ ∩ Y) :=
      Set.disjoint_left.2 fun ω h1 h2 => h2.1 h1.1
    have hsum : μ.real (T ∩ X ∪ Tᶜ ∩ Y) = μ.real (T ∩ X) + μ.real (Tᶜ ∩ Y) :=
      measureReal_union hdisj (mT.compl.inter mY)
    have hc : μ.real Tᶜ = 1 - μ.real T := by
      have := measureReal_compl (μ := μ) mT
      simp only [probReal_univ] at this
      exact this
    refine voteStep_spec hT hX hY (fun _ => ?_) (fun h => ?_)
    · rw [hsum]
      have hux := measureReal_union_add_inter (μ := μ) (s := T) mX
      have huy := measureReal_union_add_inter (μ := μ) (s := Tᶜ) mY
      have u1 := real_le_one (μ := μ) (T ∪ X)
      have u2 := real_le_one (μ := μ) (Tᶜ ∪ Y)
      have i1 : μ.real (T ∩ X) ≤ μ.real T := measureReal_mono Set.inter_subset_left
      have i2 : μ.real (T ∩ X) ≤ μ.real X := measureReal_mono Set.inter_subset_right
      have i3 : μ.real (Tᶜ ∩ Y) ≤ μ.real Tᶜ := measureReal_mono Set.inter_subset_left
      have i4 : μ.real (Tᶜ ∩ Y) ≤ μ.real Y := measureReal_mono Set.inter_subset_right
      have z1 : 0 ≤ μ.real (T ∩ X) := measureReal_nonneg
      have z2 : 0 ≤ μ.real (Tᶜ ∩ Y) := measureReal_nonneg
      constructor
      · have := max_le z1 (by linarith : μ.real T + μ.real X - 1 ≤ μ.real (T ∩ X))
        have := max_le z2 (by linarith : μ.real Y - μ.real T ≤ μ.real (Tᶜ ∩ Y))
        linarith
      · have := le_min i1 i2
        have := le_min (by linarith : μ.real (Tᶜ ∩ Y) ≤ 1 - μ.real T) i4
        linarith
    · obtain ⟨hi, hd⟩ := Bool.and_eq_true_iff.1 h
      have gT := measurable_event_gen E t { i | i ∈ leaves t } fun i hi => hi
      have gX := measurable_voteEv_gen E k r { i | i ∈ leavesL r } fun i hi => hi
      have gY := measurable_voteEv_gen E (k + 1) r { i | i ∈ leavesL r } fun i hi => hi
      rw [hsum, indep_inter hE (hI hi) hd gT gX,
        indep_inter hE (hI hi) hd (@MeasurableSet.compl _ _ (gen E _) gT) gY, hc]
end

end FaultTree

end Englib
