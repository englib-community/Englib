/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.Tactic.Linarith

/-!
# Averages over exchangeable items

`n + 1` items are exchangeable when permuting them does not change their joint distribution. The
last one is then as good as any other: a quantity that treats the items alike has, for the last
item, the average of its values over all the items. So a statement about *a new item* follows
from a statement about sums over `n + 1` given ones, which needs no probability. This is the
common core of split conformal prediction, of its form by group and of conformal risk control.

## Main statements

* `Statistics.exchangeable_integral_nonneg`: **if a quantity treats the items alike and its sum
  over the items is never negative, its expected value for the last item is not negative.**

## Implementation notes

The items take countably many values (as the rational numbers of a certificate do), so every
function of them is measurable.

## Tags

exchangeability, symmetry, expected value, conformal prediction

## Summary

- Contents: exchangeable items: the last one behaves on average as all of them
- Results: **a quantity that treats the items alike, with a sum that is never negative, has an
  expected value that is not negative for a new item**
-/

@[expose] public section

open MeasureTheory

namespace Englib

namespace Statistics

/-- A bounded measurable quantity has an expected value. -/
theorem integrable_of_abs_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : Ω → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ ω, |f ω| ≤ C) : Integrable f μ :=
  ⟨hf.aestronglyMeasurable, .of_bounded (C := C) (.of_forall fun ω => by simpa using hC ω)⟩

variable {Ω K : Type*} [MeasurableSpace Ω] [MeasurableSpace K] [Countable K]
  [MeasurableSingletonClass K] {n : ℕ}

/-- **A new item behaves on average as the given ones.** `S` gives `n + 1` exchangeable items;
`F v i` is a quantity of item `i` among the items `v` that depends on the item, not on its
place: permuting the items permutes it (`hF`). If its sum over the items is never negative, its
expected value for the last item is not negative. -/
theorem exchangeable_integral_nonneg (μ : Measure Ω) [IsProbabilityMeasure μ]
    (S : Ω → Fin (n + 1) → K) (hS : Measurable S)
    (hex : ∀ σ : Equiv.Perm (Fin (n + 1)), μ.map (fun ω => S ω ∘ σ) = μ.map S)
    (F : (Fin (n + 1) → K) → Fin (n + 1) → ℝ)
    (hF : ∀ (v : Fin (n + 1) → K) (σ : Equiv.Perm (Fin (n + 1))) (i : Fin (n + 1)),
      F (v ∘ σ) i = F v (σ i))
    {C : ℝ} (hC : ∀ ω i, |F (S ω) i| ≤ C) (hsum : ∀ ω, 0 ≤ ∑ i, F (S ω) i) :
    0 ≤ ∫ ω, F (S ω) (Fin.last n) ∂μ := by
  have hint : ∀ i, Integrable (fun ω => F (S ω) i) μ := fun i =>
    integrable_of_abs_le ((Measurable.of_discrete (f := fun v => F v i)).comp hS) (hC · i)
  have heq : ∀ i, ∫ ω, F (S ω) i ∂μ = ∫ ω, F (S ω) (Fin.last n) ∂μ := by
    intro i
    let σ := Equiv.swap i (Fin.last n)
    have hσ : Measurable fun ω => S ω ∘ σ :=
      (Measurable.of_discrete (f := fun v : Fin (n + 1) → K => v ∘ σ)).comp hS
    have hm : Measurable fun v : Fin (n + 1) → K => F v (Fin.last n) := .of_discrete
    calc ∫ ω, F (S ω) i ∂μ = ∫ ω, F (S ω ∘ σ) (Fin.last n) ∂μ := by
          simp only [hF, σ, Equiv.swap_apply_right]
      _ = ∫ v, F v (Fin.last n) ∂(μ.map fun ω => S ω ∘ σ) :=
          (integral_map hσ.aemeasurable hm.aestronglyMeasurable).symm
      _ = ∫ ω, F (S ω) (Fin.last n) ∂μ := by
          rw [hex σ, integral_map hS.aemeasurable hm.aestronglyMeasurable]
  have h : 0 ≤ ∑ i, ∫ ω, F (S ω) i ∂μ := by
    rw [← integral_finsetSum _ fun i _ => hint i]
    exact integral_nonneg hsum
  rw [Finset.sum_congr rfl fun i _ => heq i, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at h
  exact nonneg_of_mul_nonneg_right h (by positivity)

end Statistics

end Englib
