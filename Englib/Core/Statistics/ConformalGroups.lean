/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Statistics.Conformal
public import Englib.Core.Statistics.Exchangeable
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Conformal prediction by group: a promise for each class or operating region

The guarantee of split conformal prediction is an average: with 90% coverage overall, a rare
class or a hard operating region may be covered far less. Calibrating each group apart (*Mondrian*
conformal prediction, V. Vovk, *Conditional validity of inductive conformal predictors*,
arXiv:1209.2673) gives the promise to each group. The items carry a group: a class (of the true
answer), or a region (known from the input). For a group `g` with `m` calibration items, the
threshold is the score of rank `⌈(m + 1) (1 − α)⌉` among them, or none when that rank is above
`m`.

How many calibration items fall in the group is random too, and it need not be fixed in
advance: this file proves the guarantee for exchangeable pairs (score, group), whatever the
sizes of the groups.

## Main definitions

* `Statistics.groupScores c g`: the scores of the items of group `g`.
* `Statistics.Allowed q x`: the score `x` is at most the threshold `q`, if there is one.
* `Statistics.conformalPValue`: the share of the items that score at least as high.
* `Statistics.GroupRule g α qhat`: a rule that computes the threshold of group `g` from the
  calibration items and leaves at least the conformal rank of the group's scores at or below it.

## Main statements

* `Statistics.exchangeable_group_coverage`: **the new item is in group `g` and has an allowed
  score with probability at least `1 − α` times that of being in group `g`**: the coverage
  within the group is at least `1 − α`.
* `Statistics.exchangeable_group_alarm`: **an alarm on the scores above the threshold is false
  with probability at most `α`, within each group**; `Statistics.conformalPValue_le`: such a
  score has a conformal p-value of at most `α`.

## Implementation notes

The statements are products, not conditional probabilities, so they also hold for a group of
probability zero. With one group they are the usual guarantee.

## Tags

conformal prediction, Mondrian, class-conditional coverage, group coverage, anomaly detection,
p-value

## Summary

- Contents: conformal thresholds calibrated in each group of items (class or operating region)
- Results: **for exchangeable items the coverage is at least `1 − α` within each group**, for
  groups of any random size; an alarm above the threshold is false with probability at most `α`
  within each group
-/

@[expose] public section

open MeasureTheory Finset

namespace Englib

namespace Statistics

/-- Among the scores of a set of items, at least `k` items have fewer than `k` of the set
strictly below them, for `k` at most the size of the set. -/
theorem le_card_rank_lt_of_finset {ι K : Type*} [LinearOrder K] (s : Finset ι) (v : ι → K) {k : ℕ}
    (hk : k ≤ #s) : k ≤ #{i ∈ s | #{j ∈ s | v j < v i} < k} := by
  by_contra hlt
  rw [not_le] at hlt
  have hc := Finset.card_filter_add_card_filter_not (s := s)
    (fun i => #{j ∈ s | v j < v i} < k)
  have hne : ({i ∈ s | ¬ #{j ∈ s | v j < v i} < k} : Finset ι).Nonempty := by
    rw [← Finset.card_pos]
    omega
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image _ v hne
  rw [Finset.mem_filter] at hi
  have hsub : ({j ∈ s | v j < v i} : Finset ι) ⊆ {i ∈ s | #{j ∈ s | v j < v i} < k} := by
    intro j hj
    rw [Finset.mem_filter] at hj ⊢
    refine ⟨hj.1, ?_⟩
    by_contra hj'
    exact absurd (hmin j (Finset.mem_filter.mpr ⟨hj.1, hj'⟩)) (not_le.mpr hj.2)
  have h1 := Finset.card_le_card hsub
  have h2 := not_lt.mp hi.2
  omega

/-- The conformal rank is at least `(n + 1) (1 − α)`. -/
theorem le_conformalRank (n : ℕ) (α : ℚ) : ((n : ℚ) + 1) * (1 - α) ≤ conformalRank n α := by
  unfold conformalRank
  refine Rat.le_ceil.trans ?_
  exact_mod_cast Int.self_le_toNat _

/-- The conformal rank is at most `n + 1`, for a risk that is not negative. -/
theorem conformalRank_le {α : ℚ} (hα : 0 ≤ α) (n : ℕ) : conformalRank n α ≤ n + 1 := by
  unfold conformalRank
  rw [Int.toNat_le, Rat.ceil_le_iff]
  push_cast
  nlinarith [(Nat.cast_nonneg n : (0 : ℚ) ≤ n)]

/-- The **conformal p-value** of a score among the scores of `n` calibration items: the share of
the `n + 1` items, the new one included, that score at least as high. -/
def conformalPValue (c : List ℚ) (x : ℚ) : ℚ :=
  ((c.countP fun s => decide (x ≤ s) : ℕ) + 1) / (c.length + 1)

/-- **A score above the threshold has a p-value of at most `α`**, for any threshold with at least
the conformal rank of the scores at or below it. -/
theorem conformalPValue_le {c : List ℚ} {α t x : ℚ} (ht : conformalRank c.length α ≤ countLe c t)
    (hx : t < x) : conformalPValue c x ≤ α := by
  have h1 : c.countP (fun s => decide (x ≤ s)) + countLe c t ≤ c.length := by
    have h := List.length_eq_countP_add_countP (l := c) fun s => decide (s ≤ t)
    have h2 : c.countP (fun s => decide (x ≤ s)) ≤ c.countP fun s => ¬ decide (s ≤ t) :=
      List.countP_mono_left fun s _ hs => by
        simp only [decide_eq_true_eq] at hs ⊢
        exact not_le.mpr (hx.trans_le hs)
    unfold countLe
    omega
  have h2 := le_conformalRank c.length α
  have h3 : ((c.countP fun s => decide (x ≤ s) : ℕ) : ℚ) + conformalRank c.length α ≤ c.length := by
    exact_mod_cast (Nat.add_le_add_left ht _).trans h1
  rw [conformalPValue, div_le_iff₀ (by positivity)]
  linarith

variable {Γ : Type*} [DecidableEq Γ] {n : ℕ}

/-- The scores of the items of group `g`, in order. An item is a score and a group. -/
def groupScores (c : Fin n → ℚ × Γ) (g : Γ) : List ℚ :=
  ((List.ofFn c).filter fun x => decide (x.2 = g)).map Prod.fst

theorem length_groupScores (c : Fin n → ℚ × Γ) (g : Γ) :
    (groupScores c g).length = #{j | (c j).2 = g} := by
  rw [groupScores, List.length_map, ← List.countP_eq_length_filter, List.countP_ofFn]
  simp

theorem countLt_groupScores (c : Fin n → ℚ × Γ) (g : Γ) (x : ℚ) :
    countLt (groupScores c g) x = #{j | (c j).2 = g ∧ (c j).1 < x} := by
  rw [countLt, groupScores, List.countP_map, List.countP_filter, List.countP_ofFn]
  simp [and_comm]

/-- The score is at most the threshold, when there is one. Without a threshold (too few
calibration items) every score is allowed. -/
def Allowed (q : Option ℚ) (x : ℚ) : Prop := ∀ t, q = some t → x ≤ t

/-- `qhat` computes a threshold for group `g`, or none, from any calibration items, and when it
gives one, at least `⌈(m + 1) (1 − α)⌉` of the `m` scores of the group are at or below it. The
score of that rank does, and so does anything larger. -/
def GroupRule (g : Γ) (α : ℚ) (qhat : (Fin n → ℚ × Γ) → Option ℚ) : Prop :=
  ∀ c t, qhat c = some t →
    conformalRank (groupScores c g).length α ≤ countLe (groupScores c g) t

section Probability

variable [MeasurableSpace Γ] [Countable Γ] [MeasurableSingletonClass Γ]
  {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- **Coverage within a group.** `S` gives `n` calibration items and, last, a new one, each a
score and a group; they are exchangeable. For a threshold rule of group `g`, the probability
that the new item is in group `g` and has an allowed score is at least `1 − α` times the
probability that it is in group `g`. The sizes of the groups are random. The probability is over
the calibration items and the new one together. -/
theorem exchangeable_group_coverage (S : Ω → Fin (n + 1) → ℚ × Γ) (hS : Measurable S)
    (hex : ∀ σ : Equiv.Perm (Fin (n + 1)), μ.map (fun ω => S ω ∘ σ) = μ.map S)
    (g : Γ) {α : ℚ} (hα : 0 ≤ α) (qhat : (Fin n → ℚ × Γ) → Option ℚ)
    (hq : GroupRule g α qhat) :
    (1 - (α : ℝ)) * μ.real {ω | (S ω (Fin.last n)).2 = g} ≤
      μ.real {ω | (S ω (Fin.last n)).2 = g ∧
        Allowed (qhat fun j => S ω j.castSucc) (S ω (Fin.last n)).1} := by
  classical
  -- the group's items, and those of them of low rank
  let s : (Fin (n + 1) → ℚ × Γ) → Finset (Fin (n + 1)) := fun v => {i | (v i).2 = g}
  let k : (Fin (n + 1) → ℚ × Γ) → ℕ := fun v => conformalRank (#(s v) - 1) α
  let low : (Fin (n + 1) → ℚ × Γ) → Fin (n + 1) → Prop := fun v i =>
    #{j ∈ s v | (v j).1 < (v i).1} < k v
  let F : (Fin (n + 1) → ℚ × Γ) → Fin (n + 1) → ℝ := fun v i =>
    (if (v i).2 = g ∧ low v i then 1 else 0) - (1 - (α : ℝ)) * if (v i).2 = g then 1 else 0
  have hcard : ∀ (v : Fin (n + 1) → ℚ × Γ) (σ : Equiv.Perm (Fin (n + 1))) (p : ℚ × Γ → Prop)
      [DecidablePred p], #{j | p ((v ∘ σ) j)} = #{j | p (v j)} := fun v σ p _ =>
    Finset.card_equiv σ fun j => by simp
  have hF : ∀ (v : Fin (n + 1) → ℚ × Γ) (σ : Equiv.Perm (Fin (n + 1))) (i : Fin (n + 1)),
      F (v ∘ σ) i = F v (σ i) := by
    intro v σ i
    have h1 : #(s (v ∘ σ)) = #(s v) := hcard v σ fun x => x.2 = g
    have h2 : #{j ∈ s (v ∘ σ) | ((v ∘ σ) j).1 < (v (σ i)).1} =
        #{j ∈ s v | (v j).1 < (v (σ i)).1} := by
      simp only [s, Finset.filter_filter]
      exact hcard v σ fun x => x.2 = g ∧ x.1 < (v (σ i)).1
    have h3 : low (v ∘ σ) i ↔ low v (σ i) := by
      simp only [low, k, h1]
      rw [← h2]
      rfl
    simp only [F, h3, Function.comp_apply]
  have hsum : ∀ v, 0 ≤ ∑ i, F v i := by
    intro v
    simp only [F, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole, sub_nonneg]
    change (1 - (α : ℝ)) * (#(s v) : ℝ) ≤ _
    rcases Nat.eq_zero_or_pos #(s v) with h0 | hpos
    · simp [h0]
    · have hk : k v ≤ #(s v) := (conformalRank_le hα _).trans (by omega)
      have h1 := le_card_rank_lt_of_finset (s v) (fun i => (v i).1) hk
      have h2 : ((#(s v) : ℚ)) * (1 - α) ≤ k v := by
        have := le_conformalRank (#(s v) - 1) α
        rwa [Nat.cast_sub hpos, Nat.cast_one, sub_add_cancel] at this
      have h3 : ((#(s v) : ℝ)) * (1 - α) ≤ k v := by exact_mod_cast h2
      have h4 : (k v : ℝ) ≤ #{i ∈ s v | low v i} := by exact_mod_cast h1
      rw [Finset.filter_filter] at h4
      linarith
  have hb : ∀ ω i, |F (S ω) i| ≤ 1 + |1 - (α : ℝ)| := by
    intro ω i
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · split <;> simp
    · rw [abs_mul]
      refine mul_le_of_le_one_right (abs_nonneg _) ?_
      split <;> simp
  have h := exchangeable_integral_nonneg μ S hS hex F hF hb fun ω => hsum _
  have hA : MeasurableSet {ω | (S ω (Fin.last n)).2 = g} :=
    hS (MeasurableSet.of_discrete (s := {v : Fin (n + 1) → ℚ × Γ | (v (Fin.last n)).2 = g}))
  have hE : MeasurableSet {ω | (S ω (Fin.last n)).2 = g ∧ low (S ω) (Fin.last n)} :=
    hS (MeasurableSet.of_discrete
      (s := {v : Fin (n + 1) → ℚ × Γ | (v (Fin.last n)).2 = g ∧ low v (Fin.last n)}))
  have hi : ∀ {A : Set Ω} (_ : MeasurableSet A) (p : Ω → Prop) [DecidablePred p],
      A = {ω | p ω} → Integrable (fun ω => if p ω then (1 : ℝ) else 0) μ ∧
        ∫ ω, (if p ω then (1 : ℝ) else 0) ∂μ = μ.real A := by
    rintro A hAm p _ rfl
    have he : (fun ω => if p ω then (1 : ℝ) else 0) = {ω | p ω}.indicator 1 := by
      ext ω; simp [Set.indicator_apply]
    rw [he]
    exact ⟨(integrable_const (1 : ℝ)).indicator hAm, integral_indicator_one hAm⟩
  obtain ⟨i1, e1⟩ := hi hE _ rfl
  obtain ⟨i2, e2⟩ := hi hA _ rfl
  simp only [F] at h
  rw [integral_sub i1 (i2.const_mul _), integral_const_mul, e1, e2, sub_nonneg] at h
  refine h.trans (measureReal_mono ?_)
  rintro ω ⟨hg, hl⟩
  refine ⟨hg, fun t ht => ?_⟩
  refine le_of_countLt_lt _ (hq _ t ht) ?_
  have hs : ∀ (p : ℚ × Γ → Prop) [DecidablePred p], ¬ p (S ω (Fin.last n)) →
      #{j | p (S ω j)} = #{j : Fin n | p (S ω j.castSucc)} := by
    intro p _ hp
    rw [Finset.card_filter, Fin.sum_univ_castSucc, Finset.card_filter]
    simp [hp]
  have hsize : #(s (S ω)) - 1 = (groupScores (fun j : Fin n => S ω j.castSucc) g).length := by
    rw [length_groupScores]
    simp only [s]
    rw [Finset.card_filter, Fin.sum_univ_castSucc, Finset.card_filter]
    simp [hg]
  simp only [low, k, hsize, s, Finset.filter_filter] at hl
  rw [countLt_groupScores]
  rwa [hs (fun x => x.2 = g ∧ x.1 < (S ω (Fin.last n)).1) (by simp)] at hl

/-- **The rate of false alarms within a group**: with a threshold rule of group `g`, the
probability that the new item is in group `g` and scores above the threshold is at most `α`
times the probability that it is in group `g`. For a new item exchangeable with the calibration
items an alarm is false, so this is the rate of false alarms per input of the group. -/
theorem exchangeable_group_alarm (S : Ω → Fin (n + 1) → ℚ × Γ) (hS : Measurable S)
    (hex : ∀ σ : Equiv.Perm (Fin (n + 1)), μ.map (fun ω => S ω ∘ σ) = μ.map S)
    (g : Γ) {α : ℚ} (hα : 0 ≤ α) (qhat : (Fin n → ℚ × Γ) → Option ℚ)
    (hq : GroupRule g α qhat) :
    μ.real {ω | (S ω (Fin.last n)).2 = g ∧
        ¬ Allowed (qhat fun j => S ω j.castSucc) (S ω (Fin.last n)).1} ≤
      (α : ℝ) * μ.real {ω | (S ω (Fin.last n)).2 = g} := by
  have h := exchangeable_group_coverage μ S hS hex g hα qhat hq
  have hm : MeasurableSet {ω | (S ω (Fin.last n)).2 = g ∧
      Allowed (qhat fun j => S ω j.castSucc) (S ω (Fin.last n)).1} :=
    hS (MeasurableSet.of_discrete (s := {v : Fin (n + 1) → ℚ × Γ | (v (Fin.last n)).2 = g ∧
      Allowed (qhat fun j => v j.castSucc) (v (Fin.last n)).1}))
  have hsplit := measureReal_inter_add_sdiff (μ := μ) (s := {ω | (S ω (Fin.last n)).2 = g}) hm
  have h1 : {ω | (S ω (Fin.last n)).2 = g} ∩ {ω | (S ω (Fin.last n)).2 = g ∧
      Allowed (qhat fun j => S ω j.castSucc) (S ω (Fin.last n)).1} = {ω | (S ω (Fin.last n)).2 = g ∧
      Allowed (qhat fun j => S ω j.castSucc) (S ω (Fin.last n)).1} := by
    ext ω; simp
  have h2 : {ω | (S ω (Fin.last n)).2 = g} \ {ω | (S ω (Fin.last n)).2 = g ∧
      Allowed (qhat fun j => S ω j.castSucc) (S ω (Fin.last n)).1} = {ω | (S ω (Fin.last n)).2 = g ∧
      ¬ Allowed (qhat fun j => S ω j.castSucc) (S ω (Fin.last n)).1} := by
    ext ω; simp only [Set.mem_sdiff, Set.mem_ofPred_eq]; tauto
  rw [h1, h2] at hsplit
  linarith

end Probability

end Statistics

end Englib
