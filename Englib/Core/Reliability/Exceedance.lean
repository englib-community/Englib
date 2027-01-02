/-
Copyright (c) 2027 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# The probability of passing a limit, from uncertain inputs

## Summary

- Contents: inputs known as ranges with probabilities, choices independent or dependent at will
- Results: **upper bounds on the probability of an event from the cells where it can happen**

## Method

Each input is chosen in one of finitely many ways (a range with a probability). A cell is one
choice for every input. The event can happen only in some cells.

## Main statements

* `Exceedance.le_sum_cells`: the probability of the cells where it can happen bounds the event.
* `Exceedance.le_sum_potentials`: **whatever the dependence**, numbers per choice that add up to at
  least 1 on every such cell bound the event by their mean.

## Field

ANZSRC 2020 `490510`
-/

@[expose] public section

open MeasureTheory

namespace Englib.Exceedance

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- The event is no more probable than the cells where it can happen. -/
theorem le_sum_cells {C : Type*} (K : Ω → C) (cells : List C) (S : Set Ω)
    (h : ∀ ω ∈ S, K ω ∈ cells) :
    μ.real S ≤ (cells.map fun c => μ.real {ω | K ω = c}).sum := by
  have sub : S ⊆ {ω | K ω ∈ cells} := h
  refine le_trans (measureReal_mono sub) ?_
  clear h sub
  induction cells with
  | nil => simp
  | cons c cs ih =>
    have e : {ω | K ω ∈ c :: cs} = {ω | K ω = c} ∪ {ω | K ω ∈ cs} := by
      ext ω; simp
    rw [e, List.map_cons, List.sum_cons]
    exact le_trans (measureReal_union_le _ _) (add_le_add le_rfl ih)

/-- **Whatever the dependence between the choices.** Give every choice `i` of input `k` a number
`u k i ≥ 0` such that on every cell where the event can happen they add up to at least 1. Then
the probability of the event is at most `Σ_k Σ_i u k i · m k i`, where `m k i` is the probability
of the choice. -/
theorem le_sum_potentials (d : ℕ) (n : ℕ → ℕ) (K : Ω → ℕ → ℕ)
    (hK : ∀ k i, MeasurableSet {ω | K ω k = i}) (hn : ∀ ω, ∀ k < d, K ω k < n k)
    (u m : ℕ → ℕ → ℝ) (hu : ∀ k i, 0 ≤ u k i)
    (hm : ∀ k < d, ∀ i < n k, μ.real {ω | K ω k = i} = m k i) (S : Set Ω)
    (hS : ∀ ω ∈ S, 1 ≤ ∑ k ∈ Finset.range d, u k (K ω k)) :
    μ.real S ≤ ∑ k ∈ Finset.range d, ∑ i ∈ Finset.range (n k), u k i * m k i := by
  set g : Ω → ℝ := fun ω => ∑ k ∈ Finset.range d, ∑ i ∈ Finset.range (n k),
    Set.indicator {ω | K ω k = i} (fun _ => u k i) ω with hg
  have gval : ∀ ω, g ω = ∑ k ∈ Finset.range d, u k (K ω k) := by
    intro ω
    refine Finset.sum_congr rfl fun k hk => ?_
    have hlt := hn ω k (Finset.mem_range.mp hk)
    rw [Finset.sum_eq_single (K ω k)]
    · simp
    · intro i _ hi
      exact Set.indicator_of_notMem (by simpa using Ne.symm hi) _
    · intro h
      exact absurd (Finset.mem_range.mpr hlt) h
  have gnn : ∀ ω, 0 ≤ g ω := fun ω => by
    rw [gval]; exact Finset.sum_nonneg fun k _ => hu _ _
  have int : ∀ k i, Integrable (Set.indicator {ω | K ω k = i} fun _ => u k i) μ :=
    fun k i => (integrable_const _).indicator (hK k i)
  have gint : Integrable g μ :=
    integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun i _ => int k i
  have markov := mul_meas_ge_le_integral_of_nonneg (ae_of_all μ gnn) gint 1
  have sub : S ⊆ {ω | 1 ≤ g ω} := fun ω hω => by
    simp only [Set.mem_ofPred_eq, gval]; exact hS ω hω
  have val : ∫ ω, g ω ∂μ = ∑ k ∈ Finset.range d, ∑ i ∈ Finset.range (n k), u k i * m k i := by
    rw [hg, integral_finsetSum _ fun k _ => integrable_finsetSum _ fun i _ => int k i]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [integral_finsetSum _ fun i _ => int k i]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [integral_indicator_const _ (hK k i), hm k (Finset.mem_range.mp hk) i
      (Finset.mem_range.mp hi), smul_eq_mul, mul_comm]
  rw [one_mul] at markov
  exact le_trans (measureReal_mono sub) (le_trans markov val.le)

end Englib.Exceedance
