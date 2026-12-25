/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Statistics.Conformal.Defs
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Finset.Max
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Split conformal prediction: the coverage guarantee

A model gives each candidate answer a *score* (small when the answer fits the input). On `n`
calibration items with known answers, the scores of the true answers are `s₁, …, sₙ`. For a
miscoverage `α`, the threshold `q` is the score of rank `k = ⌈(n + 1) (1 − α)⌉` from the
smallest, and the prediction set of a new item is the set of answers whose score is at most `q`.
The guarantee (*A Gentle Introduction to Conformal Prediction and Distribution-Free
Uncertainty Quantification*, arXiv:2107.07511):
if the `n` calibration items and the new one are **exchangeable** (their joint distribution does
not change when they are permuted, as for independent draws from one distribution), the true
answer of the new item is in its prediction set with probability at least `1 − α`.

This file proves that guarantee. Its core is a counting statement: among any `m` numbers, tied
or not, at least `k` have fewer than `k` of the others strictly below them
(`le_card_rank_lt`). The new item is covered when fewer than `k` calibration scores are strictly
below its score; by exchangeability each of the `n + 1` positions is as likely as the last to
have this property, and at least `k` of them have it in every outcome, so the last has it with
probability at least `k / (n + 1) ≥ 1 − α`.

## Main definitions

* `Statistics.countLe`, `Statistics.countLt`, `Statistics.conformalRank`,
  `Statistics.predictionSet`: what the checker computes (in `Conformal.Defs`).
* `Statistics.rank v i`: how many of the scores `v` are strictly below `v i`.

## Main statements

* `Statistics.le_card_rank_lt`: **among `m` scores, at least `k` have rank below `k`**
  (`k ≤ m`, ties allowed); `Statistics.le_countP_countLt`: the same for a list.
* `Statistics.le_of_countLt_lt`: a score with fewer than `k` calibration scores strictly below
  it is at most any threshold with at least `k` calibration scores at or below it.
* `Statistics.exchangeable_rank`: for exchangeable scores, the last one has rank below `k`
  with probability at least `k / (n + 1)`.
* `Statistics.exchangeable_coverage`: **the coverage guarantee** of any threshold rule that
  leaves at least `k` calibration scores at or below the threshold.

## Implementation notes

Scores are rational numbers (what a certificate holds), so every set of score vectors is
measurable. The guarantee is *marginal*: the probability is over the calibration items and the
new item together, not for the calibration set at hand, and not conditional on the input or on
the answer. Exchangeability is a hypothesis of the theorems: for data it is evidence. No upper
bound of the coverage is proved (it needs scores without ties).

## Tags

conformal prediction, split conformal, coverage, exchangeability, quantile, prediction set

## Summary

- Contents: split conformal prediction: ranks of scores, the threshold of rank
  `⌈(n + 1) (1 − α)⌉`, prediction sets
- Results: **the new item's score is at most the threshold with probability at least `1 − α`
  for exchangeable scores**, from a counting statement that holds with ties
-/

@[expose] public section

open MeasureTheory Finset
open scoped ENNReal

namespace Englib

namespace Statistics

section Counting

variable {K : Type*} [LinearOrder K] {m n k : ℕ}

/-- The rank of the score at position `i` among the scores `v`, from 0: how many of them are
strictly below it. Tied scores have the same rank. -/
def rank (v : Fin m → K) (i : Fin m) : ℕ := #{j | v j < v i}

/-- **Among `m` scores, at least `k` have rank below `k`**, for `k ≤ m`, with or without ties:
the positions that fail have at least `k` scores strictly below them, and the scores below the
least of those that fail do not fail. -/
theorem le_card_rank_lt (v : Fin m → K) (hk : k ≤ m) : k ≤ #{i | rank v i < k} := by
  by_contra hlt
  rw [not_le] at hlt
  have hne : ({i | ¬ rank v i < k} : Finset (Fin m)).Nonempty := by
    by_contra he
    rw [Finset.not_nonempty_iff_eq_empty] at he
    have hc := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
      (fun i => rank v i < k)
    rw [he, Finset.card_empty, Finset.card_univ, Fintype.card_fin] at hc
    omega
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image _ v hne
  rw [Finset.mem_filter] at hi
  have hsub : ({j | v j < v i} : Finset (Fin m)) ⊆
      ({i | rank v i < k} : Finset (Fin m)) := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    by_contra hj'
    exact absurd (hmin j (by simpa using hj')) (not_le.mpr hj)
  have hc := Finset.card_le_card hsub
  have h2 : k ≤ #{j | v j < v i} := not_lt.mp hi.2
  omega

/-- Permuting the scores permutes their ranks. -/
theorem rank_comp_perm (v : Fin m → K) (σ : Equiv.Perm (Fin m)) (i : Fin m) :
    rank (v ∘ σ) i = rank v (σ i) :=
  Finset.card_equiv σ fun j => by simp

/-- The rank of the last score is the number of the others strictly below it. -/
theorem rank_last (v : Fin (n + 1) → K) :
    rank v (Fin.last n) = #{j : Fin n | v j.castSucc < v (Fin.last n)} := by
  unfold rank
  rw [Finset.card_filter, Fin.sum_univ_castSucc, Finset.card_filter]
  simp

/-- **A score of rank below `k` among the calibration scores is at most the threshold**, for
any threshold `q` with at least `k` calibration scores at or below it. -/
theorem le_of_card_lt_lt (c : Fin n → K) {q x : K} (hq : k ≤ #{j | c j ≤ q})
    (hx : #{j | c j < x} < k) : x ≤ q := by
  by_contra h
  rw [not_le] at h
  have hc : #{j | c j ≤ q} ≤ #{j | c j < x} := Finset.card_le_card fun j hj => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact lt_of_le_of_lt hj h
  omega

end Counting

variable {n k : ℕ}

/-- The checker's count of the scores at most `q`, on the list of a family. -/
theorem countLe_ofFn (c : Fin n → ℚ) (q : ℚ) : countLe (List.ofFn c) q = #{j | c j ≤ q} := by
  simp [countLe]

/-- The checker's count of the scores strictly below `x`, on the list of a family. -/
theorem countLt_ofFn (c : Fin n → ℚ) (x : ℚ) : countLt (List.ofFn c) x = #{j | c j < x} := by
  simp [countLt]

/-- **In a list of scores, at least `k` entries have fewer than `k` entries strictly below
them**, for `k` at most the length; entries are counted with their repetitions. -/
theorem le_countP_countLt (l : List ℚ) (hk : k ≤ l.length) :
    k ≤ l.countP fun x => decide (countLt l x < k) := by
  obtain ⟨m, v, rfl⟩ : ∃ (m : ℕ) (v : Fin m → ℚ), l = List.ofFn v :=
    ⟨l.length, fun i => l[i], (List.ofFn_getElem (xs := l)).symm⟩
  rw [List.length_ofFn] at hk
  have h := le_card_rank_lt v hk
  rw [List.countP_ofFn]
  simp only [countLt_ofFn, decide_eq_true_eq]
  convert h
  rfl

/-- **A score with fewer than `k` calibration scores strictly below it is at most the
threshold**, for any threshold with at least `k` calibration scores at or below it (lists, as
the checker counts). -/
theorem le_of_countLt_lt (l : List ℚ) {q x : ℚ} (hq : k ≤ countLe l q)
    (hx : countLt l x < k) : x ≤ q := by
  obtain ⟨m, v, rfl⟩ : ∃ (m : ℕ) (v : Fin m → ℚ), l = List.ofFn v :=
    ⟨l.length, fun i => l[i], (List.ofFn_getElem (xs := l)).symm⟩
  rw [countLe_ofFn] at hq
  rw [countLt_ofFn] at hx
  exact le_of_card_lt_lt v hq hx

/-- The prediction set holds exactly the labels whose score is at most the threshold. -/
theorem mem_predictionSet (scores : List ℚ) (q : ℚ) (i : ℕ) :
    i ∈ predictionSet scores q ↔ ∃ h : i < scores.length, scores[i] ≤ q := by
  simp only [predictionSet, List.mem_map, List.mem_filter, decide_eq_true_eq, Prod.exists,
    exists_eq_right, List.mem_zipIdx_iff_getElem?]
  constructor
  · rintro ⟨x, hx, hq⟩
    obtain ⟨h, rfl⟩ := List.getElem?_eq_some_iff.mp (by simpa using hx)
    exact ⟨h, hq⟩
  · rintro ⟨h, hq⟩
    exact ⟨scores[i], by simp [h], hq⟩

section Probability

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- **For exchangeable scores, the last one has rank below `k` with probability at least
`k / (n + 1)`.** `S` gives the `n + 1` scores of an outcome; exchangeable means that permuting
the positions does not change the distribution of `S`. Each position is then as likely as the
last to have rank below `k`, and in every outcome at least `k` positions have it
(`le_card_rank_lt`). -/
theorem exchangeable_rank (S : Ω → Fin (n + 1) → ℚ) (hS : Measurable S)
    (hex : ∀ σ : Equiv.Perm (Fin (n + 1)), μ.map (fun ω => S ω ∘ σ) = μ.map S)
    (hk : k ≤ n + 1) :
    (k : ℝ≥0∞) / ((n + 1 : ℕ) : ℝ≥0∞) ≤ μ {ω | rank (S ω) (Fin.last n) < k} := by
  let E : Fin (n + 1) → Set (Fin (n + 1) → ℚ) := fun i => {v | rank v i < k}
  have hmeas : ∀ i, MeasurableSet (S ⁻¹' E i) := fun i => hS .of_discrete
  have heq : ∀ i, μ (S ⁻¹' E i) = μ (S ⁻¹' E (Fin.last n)) := by
    intro i
    have hσ : Measurable fun ω => S ω ∘ (Equiv.swap i (Fin.last n)) :=
      (Measurable.of_discrete (f := fun v : Fin (n + 1) → ℚ =>
        v ∘ (Equiv.swap i (Fin.last n)))).comp hS
    have h := congrArg (fun ν : Measure (Fin (n + 1) → ℚ) => ν (E (Fin.last n)))
      (hex (Equiv.swap i (Fin.last n)))
    rw [Measure.map_apply hσ .of_discrete, Measure.map_apply hS .of_discrete] at h
    rw [← h]
    congr 1
    ext ω
    simp only [E, Set.mem_preimage, Set.mem_ofPred_eq, rank_comp_perm, Equiv.swap_apply_right]
  have hpoint : ∀ ω, (k : ℝ≥0∞) ≤ ∑ i, (S ⁻¹' E i).indicator 1 ω := by
    intro ω
    have h := le_card_rank_lt (S ω) hk
    calc (k : ℝ≥0∞) ≤ ((#{i | rank (S ω) i < k} : ℕ) : ℝ≥0∞) := by exact_mod_cast h
      _ = ∑ i, (S ⁻¹' E i).indicator 1 ω := by
        rw [Finset.card_filter]
        push_cast
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [Set.indicator_apply, E]
  have hsum : (k : ℝ≥0∞) ≤ ∑ i, μ (S ⁻¹' E i) := by
    calc (k : ℝ≥0∞) = ∫⁻ _, (k : ℝ≥0∞) ∂μ := by simp
      _ ≤ ∫⁻ ω, ∑ i, (S ⁻¹' E i).indicator 1 ω ∂μ := lintegral_mono hpoint
      _ = ∑ i, μ (S ⁻¹' E i) := by
        rw [lintegral_finsetSum _ fun i _ => measurable_one.indicator (hmeas i)]
        exact Finset.sum_congr rfl fun i _ => lintegral_indicator_one (hmeas i)
  rw [Finset.sum_congr rfl fun i _ => heq i, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hsum
  exact ENNReal.div_le_of_le_mul' hsum

/-- **The coverage guarantee of split conformal prediction.** `S` gives the scores of `n`
calibration items and, last, of a new item; they are exchangeable. `qhat` is any rule that
computes a threshold from the calibration scores and leaves at least `k` of them at or below
it (the score of rank `k` from the smallest does, and so does anything larger). Then the new
score is at most the threshold with probability at least `k / (n + 1)`, so at least `a` when
`a (n + 1) ≤ k` (with `k = ⌈(n + 1) (1 − α)⌉`: at least `1 − α`). The probability is over the
calibration items and the new one together. -/
theorem exchangeable_coverage (S : Ω → Fin (n + 1) → ℚ) (hS : Measurable S)
    (hex : ∀ σ : Equiv.Perm (Fin (n + 1)), μ.map (fun ω => S ω ∘ σ) = μ.map S)
    (qhat : (Fin n → ℚ) → ℚ) (hq : ∀ c : Fin n → ℚ, k ≤ #{j | c j ≤ qhat c})
    (hk : k ≤ n + 1) {a : ℝ} (ha : a * (n + 1) ≤ k) :
    a ≤ μ.real {ω | S ω (Fin.last n) ≤ qhat fun j => S ω j.castSucc} := by
  have h1 := exchangeable_rank μ S hS hex hk
  have h2 : μ {ω | rank (S ω) (Fin.last n) < k} ≤
      μ {ω | S ω (Fin.last n) ≤ qhat fun j => S ω j.castSucc} := by
    refine measure_mono fun ω hω => ?_
    rw [Set.mem_ofPred_eq, rank_last] at hω
    exact le_of_card_lt_lt _ (hq _) hω
  have h3 := ENNReal.toReal_mono (measure_ne_top μ _) (h1.trans h2)
  rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast] at h3
  refine le_trans ?_ h3
  rw [le_div_iff₀ (by positivity)]
  push_cast
  exact ha

end Probability

end Statistics

end Englib
