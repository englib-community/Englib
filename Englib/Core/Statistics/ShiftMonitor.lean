/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.RankTree
public import Englib.Core.Statistics.ShiftMonitor.Defs
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Shift monitor: an alarm with a bounded probability of ever being false

A model in service gives each input a score. Has anything changed since the model was
validated? A monitor bets against "nothing changed": it starts with a wealth of 1, ranks each
new score among all those seen before, and bets on the rank. While the items are
**exchangeable** (permuting them does not change their joint distribution, as for independent
draws from one distribution), every rank is equally likely, so no bet has a positive average
gain, and the probability that the wealth *ever* reaches `1 / α` is at most `α` (Ville's
inequality). A wealth that high is the alarm. After a shift the new scores rank high, or low,
again and again, and the bets that say so grow exponentially.

This is a conformal test martingale (V. Vovk, *Testing randomness online*, arXiv:1906.09256).

## The rule

The bets must be fixed before the score is seen, and no list of bets in a file can show that.
So the rule is fixed here, with a name, and the checker computes every bet itself from the
earlier ranks. The rule `restarting-ranks-v1` (`ShiftMonitor.Defs`) keeps six constant bets on
the rank and gives each of them fresh money at every item, from a reserve that is never
exhausted. The money placed just after a shift was not worn down by the time before it, so the
delay grows with the logarithm of the length of that time. The idea of restarting at every item
with a slowly decreasing allocation is that of T. Liu, D. Prinster and F. Orabona, *Monitoring
for shifts at unknown times*, arXiv:2610.17343. Their monitor compares each score with a fixed
reference sample, and needs independent scores with a continuous distribution and a confidence
band for it; the one here ranks among all earlier items and needs exchangeability only, at the
price that the scores after a shift slowly become part of what is normal.

## Ties

With equal scores the ranks are not equally likely, and bets that depend on earlier ranks can
gain on average. An item is therefore a score with a second number, drawn at random by the
user, that orders equal scores. Nothing is assumed about how often two items are still equal:
the event bounded here is an alarm *before any two equal items*, and the checker stops at the
first item equal to an earlier one.

## Main definitions

* `ShiftMonitor.rankAt z t`: how many of the items before `t` are below item `t`;
  `ShiftMonitor.rankList z n`: these ranks for the first `n` items.
* `ShiftMonitor.Fair W`: a wealth computed from the ranks whose average over the next rank is
  at most its present value.
* `ShiftMonitor.Exchangeable μ S`: permuting the first `n` items does not change their
  distribution, for every `n`.
* `ShiftMonitor.Raised W c z n`: the wealth reaches `c` within the first `n` items, before two
  equal ones.

## Main statements

* `ShiftMonitor.mul_measure_raised_le`: **Ville's inequality for ranks**: for exchangeable
  items and any fair wealth, `c` times the probability of ever reaching `c` is at most the
  starting wealth; `ShiftMonitor.mul_measure_raised_le_of_le` for the first `N` items only.
* `ShiftMonitor.exchangeable_of_iIndepFun`: independent draws from one distribution are
  exchangeable.
* `ShiftMonitor.fair_wealthAfter`: the rule `restarting-ranks-v1` is fair, rounding included.
* `ShiftMonitor.measure_alarm_le`: **the probability that the rule ever raises a false alarm is
  at most `α`**.
* `ShiftMonitor.run_right`: what the checker computes is this rule on the log: the first item
  at which the alarm is due, or that none is, or the first item equal to an earlier one.

## Implementation notes

Mathlib has Doob's maximal inequality for submartingales, not Ville's inequality for
nonnegative supermartingales. The proof here needs neither conditional expectations nor stopping
times: it follows the tree of rank sequences, and only uses that the `n!` orders of `n` items
are equally likely. Only the false alarms are bounded; nothing is proved about how soon a real
shift is found.

## Tags

distribution shift, drift, monitoring, conformal test martingale, exchangeability, Ville's
inequality, testing by betting, false alarm

## Summary

- Contents: a monitor of a model in service that bets on the rank of each new score among the
  earlier ones, with a fixed and named betting rule
- Results: **if nothing has changed (exchangeable items), the probability of ever raising an
  alarm is at most `α`**, with ties and rounding accounted for; the checker's fast ranks are
  the ranks of the statement
-/

@[expose] public section

open MeasureTheory Finset
open scoped ENNReal

namespace Englib

namespace ShiftMonitor

section Ranks

variable {L : Type*} [LinearOrder L] {z z' : ℕ → L} {n : ℕ}

/-- The rank of item `t` among the earlier ones, from 0: how many of the items before `t` are
strictly below it. -/
def rankAt (z : ℕ → L) (t : ℕ) : ℕ := #{i ∈ range t | z i < z t}

/-- The ranks of the first `n` items, each among the items before it. -/
def rankList (z : ℕ → L) (n : ℕ) : List ℕ := (List.range n).map (rankAt z)

/-- No two of the first `n` items are equal. -/
def Distinct (z : ℕ → L) (n : ℕ) : Prop := ∀ i < n, ∀ j < n, z i = z j → i = j

omit [LinearOrder L] in
theorem Distinct.mono {m : ℕ} (h : Distinct z n) (hm : m ≤ n) : Distinct z m :=
  fun i hi j hj => h i (hi.trans_le hm) j (hj.trans_le hm)

@[simp] theorem length_rankList (z : ℕ → L) (n : ℕ) : (rankList z n).length = n := by
  simp [rankList]

theorem rankList_succ (z : ℕ → L) (n : ℕ) : rankList z (n + 1) = rankList z n ++ [rankAt z n] := by
  simp [rankList, List.range_succ]

theorem rankAt_le (z : ℕ → L) (t : ℕ) : rankAt z t ≤ t :=
  (Finset.card_filter_le _ _).trans (Finset.card_range t).le

/-- Two sequences whose earlier items are in the same order and whose new item has the same rank
place the new item alike (one direction). -/
theorem lt_new_of_lt_new (hz' : Distinct z' (n + 1))
    (hord : ∀ i < n, ∀ j < n, (z i < z j ↔ z' i < z' j)) (hr : rankAt z n = rankAt z' n)
    {i : ℕ} (hi : i < n) (h : z i < z n) : z' i < z' n := by
  by_contra hn
  have hne : z' i ≠ z' n := fun he => absurd (hz' i (by omega) n (by omega) he) (by omega)
  have hlt : z' n < z' i := lt_of_le_of_ne (not_lt.mp hn) hne.symm
  have hsub : ({j ∈ range n | z' j < z' n} : Finset ℕ) ⊂ {j ∈ range n | z j < z n} := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨fun j hj => ?_, fun he => ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
      exact ⟨hj.1, ((hord j hj.1 i hi).mpr (hj.2.trans hlt)).trans h⟩
    · have : i ∈ ({j ∈ range n | z' j < z' n} : Finset ℕ) := by
        rw [he]; simp [hi, h]
      simp only [Finset.mem_filter] at this
      exact hn this.2
  have := Finset.card_lt_card hsub
  unfold rankAt at hr
  omega

/-- **The ranks determine the order**: two sequences of distinct items with the same ranks are in
the same order. -/
theorem lt_iff_lt_of_rankList_eq (hz : Distinct z n) (hz' : Distinct z' n)
    (h : rankList z n = rankList z' n) : ∀ i < n, ∀ j < n, (z i < z j ↔ z' i < z' j) := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    rw [rankList_succ, rankList_succ] at h
    obtain ⟨h1, h2⟩ := List.append_inj' h rfl
    have hr : rankAt z n = rankAt z' n := by simpa using h2
    have hord := ih (hz.mono n.le_succ) (hz'.mono n.le_succ) h1
    have hnew : ∀ i < n, (z i < z n ↔ z' i < z' n) := fun i hi =>
      ⟨lt_new_of_lt_new hz' hord hr hi,
        lt_new_of_lt_new hz (fun a ha b hb => (hord a ha b hb).symm) hr.symm hi⟩
    have hflip : ∀ {w : ℕ → L}, Distinct w (n + 1) → ∀ i < n, (w n < w i ↔ ¬ w i < w n) := by
      intro w hw i hi
      have hne : w i ≠ w n := fun he => absurd (hw i (by omega) n (by omega) he) (by omega)
      exact ⟨fun h => h.not_gt, fun h => lt_of_le_of_ne (not_lt.mp h) hne.symm⟩
    intro i hi j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · exact hord i hi j hj
      · exact hnew i hi
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · rw [hflip hz j hj, hflip hz' j hj, hnew j hj]
      · simp

end Ranks

section Ville

variable {Ω K L : Type*} [MeasurableSpace Ω] [MeasurableSpace K] [LinearOrder L]

/-- The items are **exchangeable**: for every `n`, permuting the first `n` items does not change
their joint distribution. Independent draws from one distribution are exchangeable; items after
a change of distribution are not. -/
def Exchangeable (μ : Measure Ω) (S : Ω → ℕ → K) : Prop :=
  ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)),
    μ.map (fun ω (i : Fin n) => S ω (σ i)) = μ.map fun ω (i : Fin n) => S ω i

/-- **Independent draws from one distribution are exchangeable.** -/
theorem exchangeable_of_iIndepFun {μ : Measure Ω} [IsProbabilityMeasure μ] {S : Ω → ℕ → K}
    (hS : ∀ i, Measurable fun ω => S ω i)
    (hind : ProbabilityTheory.iIndepFun (fun i ω => S ω i) μ)
    (hid : ∀ i, μ.map (fun ω => S ω i) = μ.map fun ω => S ω 0) : Exchangeable μ S := by
  intro n σ
  have h1 := (ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map fun i => (hS _).aemeasurable).mp
    (hind.precomp (g := fun i : Fin n => (σ i : ℕ)) (Fin.val_injective.comp σ.injective))
  have h2 := (ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map fun i => (hS _).aemeasurable).mp
    (hind.precomp (g := fun i : Fin n => (i : ℕ)) Fin.val_injective)
  refine h1.trans (Eq.trans ?_ h2.symm)
  congr 1
  funext i
  exact (hid _).trans (hid _).symm

/-- A wealth computed from the ranks is **fair**: whatever the ranks so far, its average over the
equally likely ranks of the next item is at most its present value. -/
def Fair (W : List ℕ → ℝ≥0∞) : Prop :=
  ∀ rs : List ℕ, ∑ r ∈ range (rs.length + 1), W (rs ++ [r]) ≤ (rs.length + 1 : ℕ) * W rs

/-- The wealth `W` reaches the level `c` at some item among the first `n`, and the items up to
that one are distinct. -/
def Raised (W : List ℕ → ℝ≥0∞) (c : ℝ≥0∞) (z : ℕ → L) (n : ℕ) : Prop :=
  ∃ t ≤ n, Distinct z t ∧ c ≤ W (rankList z t)

variable {μ : Measure Ω} {S : Ω → ℕ → K} (key : K → L)

/-- The probability that the first `n` items come in increasing order. -/
noncomputable def sortedMass (μ : Measure Ω) (S : Ω → ℕ → K) (n : ℕ) : ℝ≥0∞ :=
  μ {ω | StrictMono fun i : Fin n => key (S ω i)}

variable [Countable K] [MeasurableSingletonClass K]

/-- Every order of the first `n` items is as likely as the increasing one. -/
theorem measure_perm_eq (hS : ∀ i, Measurable fun ω => S ω i) {n : ℕ} (σ : Equiv.Perm (Fin n))
    (hex : μ.map (fun ω (i : Fin n) => S ω (σ i)) = μ.map fun ω (i : Fin n) => S ω i) :
    μ {ω | StrictMono fun i : Fin n => key (S ω (σ i))} = sortedMass key μ S n := by
  have h := congrArg (fun ν : Measure (Fin n → K) => ν {v | StrictMono fun i => key (v i)}) hex
  rwa [Measure.map_apply (Measurable.of_eval fun i => hS _) .of_discrete,
    Measure.map_apply (Measurable.of_eval fun i => hS _) .of_discrete] at h

/-- Any given sequence of ranks of distinct items is at most as likely as the increasing
order. -/
theorem measure_rankList_le (hS : ∀ i, Measurable fun ω => S ω i) {n : ℕ}
    (hex : ∀ σ : Equiv.Perm (Fin n),
      μ.map (fun ω (i : Fin n) => S ω (σ i)) = μ.map fun ω (i : Fin n) => S ω i)
    (rs : List ℕ) :
    μ {ω | Distinct (fun i => key (S ω i)) n ∧ rankList (fun i => key (S ω i)) n = rs} ≤
      sortedMass key μ S n := by
  by_cases hne : ∃ ω₀, Distinct (fun i => key (S ω₀ i)) n ∧
      rankList (fun i => key (S ω₀ i)) n = rs
  · obtain ⟨ω₀, hd, hr⟩ := hne
    let v : Fin n → L := fun i => key (S ω₀ i)
    have hinj : Function.Injective v := fun i j h => Fin.ext (hd i i.isLt j j.isLt h)
    have hsort : StrictMono (v ∘ Tuple.sort v) :=
      (Tuple.monotone_sort v).strictMono_of_injective (hinj.comp (Tuple.sort v).injective)
    rw [← measure_perm_eq key hS (Tuple.sort v) (hex _)]
    refine measure_mono fun ω hω i j hij => ?_
    exact (lt_iff_lt_of_rankList_eq hω.1 hd (hω.2.trans hr.symm) _ (Fin.is_lt _) _
      (Fin.is_lt _)).mpr (hsort hij)
  · have : {ω | Distinct (fun i => key (S ω i)) n ∧ rankList (fun i => key (S ω i)) n = rs} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun ω hω => hne ⟨ω, hω⟩
    simp [this]

/-- The increasing order of `n + 1` items is at most `1 / (n + 1)` times as likely as that of
the first `n`: the last item can take each of the `n + 1` places. -/
theorem succ_mul_sortedMass_le (hS : ∀ i, Measurable fun ω => S ω i) {n : ℕ}
    (hex : ∀ σ : Equiv.Perm (Fin (n + 1)),
      μ.map (fun ω (i : Fin (n + 1)) => S ω (σ i)) = μ.map fun ω (i : Fin (n + 1)) => S ω i) :
    ((n + 1 : ℕ) : ℝ≥0∞) * sortedMass key μ S (n + 1) ≤ sortedMass key μ S n := by
  let τ : Fin (n + 1) → Equiv.Perm (Fin (n + 1)) := fun p =>
    (finSuccEquiv' p).trans finSuccEquivLast.symm
  have hτ : ∀ p, τ p p = Fin.last n := fun p => by simp [τ]
  have hτ' : ∀ p i, τ p (p.succAbove i) = i.castSucc := fun p i => by simp [τ]
  let E : Fin (n + 1) → Set Ω := fun p =>
    {ω | StrictMono fun i : Fin (n + 1) => key (S ω (τ p i))}
  have hmeas : ∀ p, MeasurableSet (E p) := fun p =>
    (Measurable.of_eval (f := fun ω (i : Fin (n + 1)) => S ω (τ p i)) fun i => hS _)
      (MeasurableSet.of_discrete (s := {v : Fin (n + 1) → K | StrictMono fun i => key (v i)}))
  have hdisj : Pairwise (Function.onFun Disjoint E) := by
    intro p q hpq
    refine Set.disjoint_left.mpr fun ω hp hq => hpq ?_
    have hrange : Set.range (fun i => key (S ω (τ p i))) =
        Set.range fun i => key (S ω (τ q i)) := by
      have h : ∀ r, Set.range (fun i => key (S ω (τ r i))) =
          Set.range fun i : Fin (n + 1) => key (S ω i) := fun r =>
        (τ r).surjective.range_comp fun i : Fin (n + 1) => key (S ω i)
      rw [h, h]
    have heq := (StrictMono.range_inj_of_wellFoundedLT hp hq).mp hrange
    refine hp.injective ?_
    have h1 := congrFun heq q
    simp only [hτ] at h1 ⊢
    exact h1.symm
  have hsub : (⋃ p, E p) ⊆ {ω | StrictMono fun i : Fin n => key (S ω i)} := by
    intro ω hω
    obtain ⟨p, hp⟩ := Set.mem_iUnion.mp hω
    have h := StrictMono.comp hp (Fin.strictMono_succAbove p)
    refine fun i j hij => ?_
    have := h hij
    simpa [hτ'] using this
  calc ((n + 1 : ℕ) : ℝ≥0∞) * sortedMass key μ S (n + 1) = ∑ p, μ (E p) := by
        rw [Finset.sum_congr rfl fun p _ => measure_perm_eq key hS (τ p) (hex _)]
        simp
    _ = μ (⋃ p, E p) := by
        rw [measure_iUnion hdisj hmeas, tsum_fintype]
    _ ≤ sortedMass key μ S n := measure_mono hsub

/-- The step of Ville's inequality along the tree of rank sequences: after the ranks `rs`, the
probability of reaching the level within `m` more items. -/
theorem mul_measure_from_le (hS : ∀ i, Measurable fun ω => S ω i) {N : ℕ}
    (hex : ∀ n ≤ N, ∀ σ : Equiv.Perm (Fin n),
      μ.map (fun ω (i : Fin n) => S ω (σ i)) = μ.map fun ω (i : Fin n) => S ω i)
    {W : List ℕ → ℝ≥0∞} (hW : Fair W) (c : ℝ≥0∞) (m : ℕ) (rs : List ℕ)
    (hm : rs.length + m ≤ N) :
    c * μ {ω | (Distinct (fun i => key (S ω i)) rs.length ∧
        rankList (fun i => key (S ω i)) rs.length = rs) ∧
        ∃ t, rs.length ≤ t ∧ t ≤ rs.length + m ∧ Distinct (fun i => key (S ω i)) t ∧
          c ≤ W (rankList (fun i => key (S ω i)) t)} ≤
      W rs * sortedMass key μ S rs.length := by
  induction m generalizing rs with
  | zero =>
    by_cases hc : c ≤ W rs
    · exact mul_le_mul' hc ((measure_mono fun _ hω => And.left hω).trans
        (measure_rankList_le key hS (hex _ (by omega)) rs))
    · refine le_of_eq_of_le ?_ zero_le
      refine mul_eq_zero_of_right _ (measure_mono_null (t := ∅) ?_ measure_empty)
      rintro ω ⟨⟨_, hr⟩, t, h1, h2, _, h3⟩
      obtain rfl : t = rs.length := by omega
      exact absurd (by rwa [hr] at h3) hc
  | succ m ih =>
    by_cases hc : c ≤ W rs
    · exact mul_le_mul' hc ((measure_mono fun _ hω => And.left hω).trans
        (measure_rankList_le key hS (hex _ (by omega)) rs))
    · let A : List ℕ → Set Ω := fun rs => {ω | (Distinct (fun i => key (S ω i)) rs.length ∧
        rankList (fun i => key (S ω i)) rs.length = rs) ∧
        ∃ t, rs.length ≤ t ∧ t ≤ rs.length + m ∧ Distinct (fun i => key (S ω i)) t ∧
          c ≤ W (rankList (fun i => key (S ω i)) t)}
      have hsub : {ω | (Distinct (fun i => key (S ω i)) rs.length ∧
          rankList (fun i => key (S ω i)) rs.length = rs) ∧
          ∃ t, rs.length ≤ t ∧ t ≤ rs.length + (m + 1) ∧ Distinct (fun i => key (S ω i)) t ∧
            c ≤ W (rankList (fun i => key (S ω i)) t)} ⊆
          ⋃ r ∈ range (rs.length + 1), A (rs ++ [r]) := by
        rintro ω ⟨⟨_, hr⟩, t, h1, h2, h3, h4⟩
        have ht : rs.length + 1 ≤ t := by
          rcases h1.eq_or_lt with h | h
          · exact absurd (by rwa [← h, hr] at h4) hc
          · exact h
        refine Set.mem_biUnion (x := rankAt (fun i => key (S ω i)) rs.length) ?_ ?_
        · simpa [Nat.lt_succ_iff] using rankAt_le (fun i => key (S ω i)) rs.length
        · simp only [A, List.length_append, List.length_singleton, Set.mem_ofPred_eq]
          exact ⟨⟨h3.mono ht, by rw [rankList_succ, hr]⟩, t, ht, by omega, h3, h4⟩
      calc _ ≤ c * ∑ r ∈ range (rs.length + 1), μ (A (rs ++ [r])) :=
            mul_le_mul' le_rfl ((measure_mono hsub).trans (measure_biUnion_finset_le _ _))
        _ = ∑ r ∈ range (rs.length + 1), c * μ (A (rs ++ [r])) := Finset.mul_sum _ _ _
        _ ≤ ∑ r ∈ range (rs.length + 1),
              W (rs ++ [r]) * sortedMass key μ S (rs.length + 1) := by
            refine Finset.sum_le_sum fun r _ => ?_
            have h : c * μ (A (rs ++ [r])) ≤ _ := ih (rs ++ [r]) (by simp; omega)
            rwa [show (rs ++ [r]).length = rs.length + 1 by simp] at h
        _ = (∑ r ∈ range (rs.length + 1), W (rs ++ [r])) *
              sortedMass key μ S (rs.length + 1) := (Finset.sum_mul _ _ _).symm
        _ ≤ (rs.length + 1 : ℕ) * W rs * sortedMass key μ S (rs.length + 1) :=
            mul_le_mul' (hW rs) le_rfl
        _ = W rs * ((rs.length + 1 : ℕ) * sortedMass key μ S (rs.length + 1)) := by ring
        _ ≤ W rs * sortedMass key μ S rs.length :=
            mul_le_mul' le_rfl (succ_mul_sortedMass_le key hS (hex _ (by omega)))

variable [IsProbabilityMeasure μ]

/-- **Ville's inequality for ranks, for a log of at most `N` items**: when the first `n ≤ N`
items are exchangeable, `c` times the probability that a fair wealth reaches `c` within `N`
items (before two equal ones) is at most the starting wealth. -/
theorem mul_measure_raised_le_of_le (hS : ∀ i, Measurable fun ω => S ω i) (N : ℕ)
    (hex : ∀ n ≤ N, ∀ σ : Equiv.Perm (Fin n),
      μ.map (fun ω (i : Fin n) => S ω (σ i)) = μ.map fun ω (i : Fin n) => S ω i)
    {W : List ℕ → ℝ≥0∞} (hW : Fair W) (c : ℝ≥0∞) :
    c * μ {ω | Raised W c (fun i => key (S ω i)) N} ≤ W [] := by
  have h := mul_measure_from_le key hS hex hW c N [] (by simp)
  refine le_trans (mul_le_mul' le_rfl (measure_mono fun ω hω => ?_))
    (h.trans (mul_le_of_le_one_right' prob_le_one))
  obtain ⟨t, ht, hd, hc⟩ := hω
  exact ⟨⟨fun i hi => absurd hi (by simp), rfl⟩, t, by simp, by simpa using ht, hd, hc⟩

/-- **Ville's inequality for ranks**: for exchangeable items and a fair wealth, `c` times the
probability that the wealth *ever* reaches `c` (before two equal items) is at most the starting
wealth. Nothing is assumed about ties, about the distribution of the items or about the length
of the log. -/
theorem mul_measure_raised_le (hS : ∀ i, Measurable fun ω => S ω i) (hex : Exchangeable μ S)
    {W : List ℕ → ℝ≥0∞} (hW : Fair W) (c : ℝ≥0∞) :
    c * μ {ω | ∃ n, Raised W c (fun i => key (S ω i)) n} ≤ W [] := by
  have hU : {ω | ∃ n, Raised W c (fun i => key (S ω i)) n} =
      ⋃ n, {ω | Raised W c (fun i => key (S ω i)) n} := by ext; simp
  have hmono : Monotone fun n => {ω | Raised W c (fun i => key (S ω i)) n} :=
    fun a b hab ω ⟨t, ht, h⟩ => ⟨t, ht.trans hab, h⟩
  rw [hU, hmono.measure_iUnion, ENNReal.mul_iSup]
  exact iSup_le fun N => mul_measure_raised_le_of_le key hS N (fun n _ => hex n) hW c

end Ville

section Rule

theorem sum_two_mul_add_one (t : ℕ) : ∑ s ∈ range t, (2 * s + 1) = t * t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Finset.sum_range_succ, ih]; ring

/-- **Each bet is fair**: over the `t` equally likely ranks of the item number `t`, the payouts
of a stake `c` add up to at most `t c`. -/
theorem sum_payout_le (b : RankBet) (hb : b.size ≤ betParts) {t : ℕ} (ht : 0 < t) (c : ℕ) :
    ∑ r ∈ range t, b.payout t r c ≤ t * c := by
  have hsum : ∑ r ∈ range t, ((betParts - b.size) * t +
      b.size * (2 * (if b.up then r else t - 1 - r) + 1)) = betParts * t * t := by
    rw [Finset.sum_add_distrib, Finset.sum_const, ← Finset.mul_sum]
    have : ∑ r ∈ range t, (2 * (if b.up then r else t - 1 - r) + 1) = t * t := by
      cases b.up
      · simpa using (Finset.sum_range_reflect (fun s => 2 * s + 1) t).trans
          (sum_two_mul_add_one t)
      · simpa using sum_two_mul_add_one t
    rw [this, Finset.card_range, smul_eq_mul]
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hb
    rw [hd, Nat.add_sub_cancel_left]
    ring
  have hpos : 0 < betParts * t := Nat.mul_pos (by decide) ht
  refine Nat.le_of_mul_le_mul_left ?_ hpos
  rw [Finset.mul_sum]
  calc ∑ r ∈ range t, betParts * t * b.payout t r c
      ≤ ∑ r ∈ range t, c * ((betParts - b.size) * t +
          b.size * (2 * (if b.up then r else t - 1 - r) + 1)) :=
        Finset.sum_le_sum fun r _ => Nat.mul_div_le _ _
    _ = betParts * t * (t * c) := by rw [← Finset.mul_sum, hsum]; ring

theorem sum_payouts_le (bs : List RankBet) (hb : ∀ b ∈ bs, b.size ≤ betParts) {t : ℕ}
    (ht : 0 < t) (a : ℕ) (cs : List ℕ) :
    ∑ r ∈ range t, (List.zipWith (fun b c => b.payout t r (c + a)) bs cs).sum ≤
      t * (cs.sum + bs.length * a) := by
  induction bs generalizing cs with
  | nil => simp
  | cons b bs ih =>
    cases cs with
    | nil => simp
    | cons c cs =>
      simp only [List.zipWith_cons_cons, List.sum_cons, Finset.sum_add_distrib, List.length_cons]
      have h1 := sum_payout_le b (hb b (by simp)) ht (c + a)
      have h2 := ih (fun b' h => hb b' (by simp [h])) cs
      calc _ ≤ t * (c + a) + t * (cs.sum + bs.length * a) := Nat.add_le_add h1 h2
        _ = _ := by ring

/-- One item changes the wealth fairly: over the equally likely ranks of the next item, the
wealth after it adds up to at most that many times the present one. -/
theorem sum_wealth_step_le (reference : ℕ) (m : State) :
    ∑ r ∈ range (m.items + 1), (m.step reference r).wealth ≤ (m.items + 1) * m.wealth := by
  unfold State.step
  by_cases h : m.items + 1 ≤ reference
  · simp [h, State.wealth]
  · simp only [h, ite_false, State.wealth, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_range, smul_eq_mul]
    set a := min (freshStake (m.items + 1 - reference)) (m.reserve / bets.length)
    have ha : bets.length * a ≤ m.reserve :=
      (Nat.mul_le_mul_left _ (min_le_right _ _)).trans (Nat.mul_div_le _ _)
    have h1 := sum_payouts_le bets (by decide) (Nat.succ_pos m.items) a m.stakes
    calc _ ≤ (m.items + 1) * (m.reserve - bets.length * a) +
          (m.items + 1) * (m.stakes.sum + bets.length * a) := Nat.add_le_add_left h1 _
      _ = (m.items + 1) * (m.reserve + m.stakes.sum) := by
        rw [← Nat.mul_add]
        congr 1
        omega

theorem items_step (reference : ℕ) (m : State) (r : ℕ) :
    (m.step reference r).items = m.items + 1 := by
  simp only [State.step]
  split <;> rfl

theorem items_foldl (reference : ℕ) (rs : List ℕ) (m : State) :
    (rs.foldl (State.step reference) m).items = m.items + rs.length := by
  induction rs generalizing m with
  | nil => rfl
  | cons r rs ih => rw [List.foldl_cons, ih, items_step, List.length_cons]; omega

/-- **The rule `restarting-ranks-v1` is fair**, its rounding included. -/
theorem fair_wealthAfter (reference : ℕ) : Fair fun rs => (wealthAfter reference rs : ℝ≥0∞) := by
  intro rs
  have h := sum_wealth_step_le reference (rs.foldl (State.step reference) start)
  rw [items_foldl, show start.items = 0 from rfl, Nat.zero_add] at h
  simp only [wealthAfter, stateAfter, List.foldl_append, List.foldl_cons, List.foldl_nil]
  exact_mod_cast h

/-- The starting wealth. -/
theorem wealthAfter_nil (reference : ℕ) : wealthAfter reference [] = unit := by
  simp [wealthAfter, stateAfter, State.wealth, start]

/-- The rule raises its alarm within the first `n` items `z`: at some item the wealth reaches
the level of the false-alarm rate `α`, and the items up to that one are distinct. -/
def Alarm {L : Type*} [LinearOrder L] (reference : ℕ) (α : ℚ) (z : ℕ → L) (n : ℕ) : Prop :=
  ∃ t ≤ n, Distinct z t ∧ alarmLevel α ≤ wealthAfter reference (rankList z t)

theorem unit_le_mul_alarmLevel {α : ℚ} (hα : 0 < α) : (unit : ℚ) ≤ α * alarmLevel α := by
  have h : (unit : ℚ) / α ≤ alarmLevel α := by
    refine (Rat.le_ceil (x := (unit : ℚ) / α)).trans ?_
    exact_mod_cast Int.self_le_toNat _
  rwa [div_le_iff₀' hα] at h

/-- **If nothing has changed, the probability that the rule ever raises an alarm is at most
`α`.** `S` gives the items of an outcome, in the order they arrive (the reference ones first);
they are exchangeable; `key` orders them. The bound holds for a log of any length, watched for
as long as one wishes, and for any distribution, ties included (an alarm counts only before two
equal items, where the checker stops). It is a probability over the whole log, before it is
seen: it is not the probability that a given alarm is false. -/
theorem measure_alarm_le {Ω K L : Type*} [MeasurableSpace Ω] [MeasurableSpace K] [Countable K]
    [MeasurableSingletonClass K] [LinearOrder L] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (S : Ω → ℕ → K) (hS : ∀ i, Measurable fun ω => S ω i) (hex : Exchangeable μ S)
    (key : K → L) (reference : ℕ) {α : ℚ} (hα : 0 < α) :
    μ {ω | ∃ n, Alarm reference α (fun i => key (S ω i)) n} ≤ ENNReal.ofReal α := by
  have h := mul_measure_raised_le (μ := μ) (S := S) key hS hex (fair_wealthAfter reference)
    (alarmLevel α : ℝ≥0∞)
  have hstart := wealthAfter_nil reference
  have hset : {ω | ∃ n, Raised (fun rs => (wealthAfter reference rs : ℝ≥0∞))
      (alarmLevel α : ℝ≥0∞) (fun i => key (S ω i)) n} =
      {ω | ∃ n, Alarm reference α (fun i => key (S ω i)) n} := by
    simp only [Raised, Alarm, Nat.cast_le]
  rw [hset, hstart] at h
  set p := μ {ω | ∃ n, Alarm reference α (fun i => key (S ω i)) n}
  have hp : p ≠ ⊤ := measure_ne_top μ _
  have h' : (alarmLevel α : ℝ) * p.toReal ≤ unit := by
    have := ENNReal.toReal_mono (ENNReal.natCast_ne_top unit) h
    simpa using this
  have hu : (unit : ℝ) ≤ α * alarmLevel α := by exact_mod_cast unit_le_mul_alarmLevel hα
  have hupos : (0 : ℝ) < unit := by exact_mod_cast (by decide : 0 < unit)
  have hα' : (0 : ℝ) < α := by exact_mod_cast hα
  have hc : (0 : ℝ) < alarmLevel α := by
    by_contra hn
    nlinarith
  rw [ENNReal.le_ofReal_iff_toReal_le hp hα'.le]
  exact le_of_mul_le_mul_left (h'.trans (hu.trans_eq (mul_comm _ _))) hc

end Rule

section Run

/-- An item as an element of the ordered set the ranks use: by score, then by the number that
orders equal scores. -/
def Item.key (x : Item) : ℚ ×ₗ ℕ := toLex x

theorem Item.lt_iff (a b : Item) : Item.lt a b = true ↔ a.key < b.key := by
  simp [Item.lt, Item.key, Prod.Lex.toLex_lt_toLex]

theorem rankAt_eq_countP {L : Type*} [LinearOrder L] (z : ℕ → L) (n : ℕ) :
    rankAt z n = ((List.range n).map z).countP fun y => decide (y < z n) := by
  rw [List.countP_map, List.countP_eq_length_filter]
  simp [rankAt, Finset.card, Finset.filter, Finset.range, Multiset.range, Function.comp_def]

theorem distinct_succ {L : Type*} [LinearOrder L] {z : ℕ → L} {n : ℕ} (h : Distinct z n)
    (hn : ∀ i < n, z i ≠ z n) : Distinct z (n + 1) := by
  intro i hi j hj hij
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · exact h i hi j hj hij
    · exact absurd hij (hn i hi)
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · exact absurd hij.symm (hn j hj)
    · rfl

/-- What an outcome of the monitor says of a sequence `z` whose first `n` items were seen, for a
level in units:
* an alarm: at some item the wealth reaches the level for the first time, the items up to it are
  distinct, and the state given is the one after that item;
* no alarm: the `n` items are distinct, the wealth stayed below the level after each of them,
  and the state given is the final one;
* a tie at `k`: the item after the first `k` equals an earlier one, the first `k` are distinct,
  and the wealth stayed below the level so far. -/
def Outcome.Right {L : Type*} [LinearOrder L] (reference level : ℕ) (z : ℕ → L) (n : ℕ) :
    Outcome → Prop
  | .alarm m => ∃ t ≤ n, m = stateAfter reference (rankList z t) ∧ Distinct z t ∧
      level ≤ wealthAfter reference (rankList z t) ∧
      ∀ s < t, wealthAfter reference (rankList z s) < level
  | .quiet m => m = stateAfter reference (rankList z n) ∧ Distinct z n ∧
      ∀ s ≤ n, wealthAfter reference (rankList z s) < level
  | .tie k => k < n ∧ Distinct z k ∧ (∃ i < k, z i = z k) ∧
      ∀ s ≤ k, wealthAfter reference (rankList z s) < level

theorem runFrom_right {α L : Type*} [LinearOrder α] [LinearOrder L] {lt : α → α → Bool}
    (hlt : ∀ a b, lt a b = true ↔ a < b) (key : α → L) (hkey : ∀ a b, key a < key b ↔ a < b)
    (reference level : ℕ) (z : ℕ → L) (xs : List α) (n : ℕ)
    (hz : ∀ i (h : i < xs.length), z (n + i) = key xs[i]) (T : RankTree α) (seen : List α)
    (hT : T.Holds seen) (hseen : seen.map key = ((List.range n).map z).reverse)
    (hd : Distinct z n) (hlow : ∀ s ≤ n, wealthAfter reference (rankList z s) < level) :
    (runFrom lt reference level xs T (stateAfter reference (rankList z n))).Right reference level
      z (n + xs.length) := by
  have hinj : Function.Injective key := fun a b h => by
    rcases lt_trichotomy a b with h' | h' | h'
    · exact absurd h ((hkey a b).mpr h').ne
    · exact h'
    · exact absurd h ((hkey b a).mpr h').ne'
  induction xs generalizing n T seen with
  | nil => exact ⟨rfl, hd, hlow⟩
  | cons x xs ih =>
    have hx : z n = key x := hz 0 (Nat.succ_pos _)
    have hmem : x ∈ seen ↔ ∃ i < n, z i = z n := by
      rw [← List.mem_map_of_injective hinj, hseen, hx]
      simp
    have hitems : (stateAfter reference (rankList z n)).items = n := by
      rw [stateAfter, items_foldl, length_rankList]
      exact Nat.zero_add n
    unfold runFrom
    rw [hT.rank?_eq hlt x]
    by_cases hin : x ∈ seen
    · simp only [hin, ite_true, Outcome.Right, hitems, List.length_cons]
      exact ⟨by omega, hd, hmem.mp hin, hlow⟩
    · have hrank : seen.countP (fun y => decide (y < x)) = rankAt z n := by
        rw [rankAt_eq_countP, ← List.countP_reverse (l := List.map z _), ← hseen,
          List.countP_map, hx]
        exact List.countP_congr fun y _ => by simp [hkey]
      have hstep : (stateAfter reference (rankList z n)).step reference (rankAt z n) =
          stateAfter reference (rankList z (n + 1)) := by
        rw [rankList_succ, stateAfter, stateAfter, List.foldl_append]
        rfl
      have hd' : Distinct z (n + 1) :=
        distinct_succ hd fun i hi he => hin (hmem.mpr ⟨i, hi, he⟩)
      simp only [hin, ite_false, hrank, hstep]
      split
      · rename_i hl
        exact ⟨n + 1, by simp, rfl, hd', hl, fun s hs => hlow s (by omega)⟩
      · rename_i hl
        rw [List.length_cons, show n + (xs.length + 1) = n + 1 + xs.length by omega]
        refine ih (n + 1) (fun i h => ?_) _ (x :: seen) (hT.insert hlt hin) ?_ hd' fun s hs => ?_
        · rw [show n + 1 + i = n + (i + 1) by omega, hz (i + 1) (by simpa using h)]
          rfl
        · simp [List.range_succ, hseen, hx]
        · rcases hs.lt_or_eq with h | rfl
          · exact hlow s (by omega)
          · exact not_le.mp hl

theorem Item.key_injective : Function.Injective Item.key := toLex.injective

/-- **What the checker computes is the rule on the log**, for any sequence `z` that begins with
the items of the log and any level above the starting wealth. -/
theorem run_right (reference level : ℕ) (hl : unit < level) (log : List Item) (z : ℕ → ℚ ×ₗ ℕ)
    (hz : ∀ i (h : i < log.length), z i = log[i].key) :
    (run reference level log).Right reference level z log.length := by
  let _ : LinearOrder Item := LinearOrder.lift' Item.key Item.key_injective
  have h := runFrom_right (lt := Item.lt) Item.lt_iff Item.key (fun _ _ => Iff.rfl) reference
    level z log 0 (by simpa using hz) .nil [] RankTree.holds_nil rfl
    (fun i hi => absurd hi (Nat.not_lt_zero i)) fun s hs => by
      obtain rfl := Nat.le_zero.mp hs
      exact lt_of_eq_of_lt (wealthAfter_nil reference) hl
  rwa [Nat.zero_add] at h

theorem unit_lt_alarmLevel {α : ℚ} (h0 : 0 < α) (h1 : α < 1) : unit < alarmLevel α := by
  have h := unit_le_mul_alarmLevel h0
  have hu : (0 : ℚ) < unit := by exact_mod_cast (by decide : 0 < unit)
  have hpos : (0 : ℚ) < alarmLevel α := by
    by_contra hn
    nlinarith
  have : (unit : ℚ) < alarmLevel α := h.trans_lt (by nlinarith)
  exact_mod_cast this

end Run

end ShiftMonitor

end Englib
