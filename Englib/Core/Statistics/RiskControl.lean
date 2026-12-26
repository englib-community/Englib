/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Statistics.Exchangeable
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Order.Fin.Basic

/-!
# Conformal risk control: a bound on an expected loss

Coverage counts misses. Many systems have a loss of another kind: the share of the defects a
detector overlooks, the length of road marked wrongly. The system has a parameter `λ` (how many
detections are kept, how wide a margin is), and the loss of every item falls as `λ` grows. From
`n` calibration items, choose a parameter `λ̂` with

`L₁(λ̂) + … + Lₙ(λ̂) + B ≤ α (n + 1)`,

where `B` bounds every loss. Then the expected loss of a new item at `λ̂` is at most `α`
(A. Angelopoulos, S. Bates, A. Fisch, L. Lei and T. Schuster, *Conformal risk control*,
arXiv:2208.02814, Theorem 1). The term `B` stands for the unknown loss of the new item.

The parameter takes finitely many values here, numbered from 0, the last one the most cautious.

## Main statements

* `Statistics.exchangeable_risk_control`: **the expected loss of a new item at the chosen
  parameter is at most `α`**.

## Implementation notes

The rule may fall back to the last value, where every loss must be at most `α`: some value must
always be allowed. A system can always have such a value, by adding one that means "do not use
the output" with no loss. The proof compares the choice with the one that would be made knowing
the loss of the new item too, which treats the `n + 1` items alike.

## Tags

conformal risk control, expected loss, false negative rate, exchangeability, calibration

## Summary

- Contents: conformal risk control: choosing the parameter of a system from the losses of
  calibration items
- Results: **for exchangeable items, bounded losses that fall with the parameter and the rule
  `Σ Lᵢ(λ̂) + B ≤ α (n + 1)`, the expected loss of a new item is at most `α`**
-/

@[expose] public section

open MeasureTheory Finset

namespace Englib

namespace Statistics

variable {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ}

/-- The first parameter at which the losses of all the items add up to at most `a` (the last
parameter when there is none). -/
def firstWithin (a : ℚ) (v : Fin n → Fin (m + 1) → ℚ) : Fin (m + 1) :=
  ({j | ∑ i, v i j ≤ a} : Finset (Fin (m + 1))).inf id

/-- **Conformal risk control.** `L` gives, for `n` calibration items and, last, a new one, the
loss at each of the `m + 1` values of the parameter; the items are exchangeable. Every loss is
between 0 and `B`, does not grow with the parameter, and is at most `α` at the last value.
`jhat` chooses a value from the calibration losses alone: one where they add up with `B` to at
most `α (n + 1)`, or the last one. Then the expected loss of the new item at the chosen value is
at most `α`. The average is over the calibration items and the new one together. -/
theorem exchangeable_risk_control (μ : Measure Ω) [IsProbabilityMeasure μ]
    (L : Ω → Fin (n + 1) → Fin (m + 1) → ℚ) (hL : Measurable L)
    (hex : ∀ σ : Equiv.Perm (Fin (n + 1)), μ.map (fun ω => L ω ∘ σ) = μ.map L)
    {α B : ℚ} (h0 : ∀ ω i j, 0 ≤ L ω i j) (hB : ∀ ω i j, L ω i j ≤ B)
    (hanti : ∀ ω i, Antitone (L ω i)) (hlast : ∀ ω i, L ω i (Fin.last m) ≤ α)
    (jhat : (Fin n → Fin (m + 1) → ℚ) → Fin (m + 1))
    (hj : ∀ c, ∑ i, c i (jhat c) + B ≤ α * (n + 1) ∨ jhat c = Fin.last m) :
    ∫ ω, (L ω (Fin.last n) (jhat fun i => L ω i.castSucc) : ℝ) ∂μ ≤ α := by
  -- the choice that would be made knowing the new item too
  let j₀ : (Fin (n + 1) → Fin (m + 1) → ℚ) → Fin (m + 1) := firstWithin (α * (n + 1))
  let F : (Fin (n + 1) → Fin (m + 1) → ℚ) → Fin (n + 1) → ℝ := fun v i => (α : ℝ) - v i (j₀ v)
  have hj₀ : ∀ v (σ : Equiv.Perm (Fin (n + 1))), j₀ (v ∘ σ) = j₀ v := by
    intro v σ
    have h : ∀ j, ∑ i, (v ∘ σ) i j = ∑ i, v i j := fun j => Equiv.sum_comp σ fun i => v i j
    simp only [j₀, firstWithin, h]
  have hwithin : ∀ ω, ∑ i, L ω i (j₀ (L ω)) ≤ α * (n + 1) := by
    intro ω
    have hne : ({j | ∑ i, L ω i j ≤ α * (n + 1)} : Finset (Fin (m + 1))).Nonempty := by
      refine ⟨Fin.last m, ?_⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, (Finset.sum_le_sum fun i _ => hlast ω i).trans ?_⟩
      simp [mul_comm]
    obtain ⟨j, hj, he⟩ := Finset.exists_mem_eq_inf _ hne id
    have : j₀ (L ω) = j := he
    rw [this]
    exact (Finset.mem_filter.mp hj).2
  have hbound : ∀ ω i, |F (L ω) i| ≤ |(α : ℝ)| + B := by
    intro ω i
    refine (abs_sub _ _).trans (add_le_add_right ?_ _)
    rw [abs_of_nonneg (by exact_mod_cast h0 ω i _)]
    exact_mod_cast hB ω i _
  have hsum : ∀ ω, 0 ≤ ∑ i, F (L ω) i := by
    intro ω
    have h : (∑ i, (L ω i (j₀ (L ω)) : ℝ)) ≤ α * (n + 1) := by exact_mod_cast hwithin ω
    simp only [F, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    linarith
  have h := exchangeable_integral_nonneg μ L hL hex F
    (fun v σ i => by simp only [F, hj₀, Function.comp_apply]) hbound hsum
  have hint : ∀ f : (Fin (n + 1) → Fin (m + 1) → ℚ) → Fin (m + 1),
      Integrable (fun ω => (L ω (Fin.last n) (f (L ω)) : ℝ)) μ := fun f =>
    integrable_of_abs_le ((Measurable.of_discrete
      (f := fun v : Fin (n + 1) → Fin (m + 1) → ℚ => (v (Fin.last n) (f v) : ℝ))).comp hL)
      (C := B) fun ω => by
        rw [abs_of_nonneg (by exact_mod_cast h0 ω _ _)]
        exact_mod_cast hB ω _ _
  have h1 : ∫ ω, (L ω (Fin.last n) (j₀ (L ω)) : ℝ) ∂μ ≤ α := by
    simp only [F] at h
    rw [integral_sub (integrable_const _) (hint j₀)] at h
    simpa using h
  refine (integral_mono (hint fun v => jhat fun i => v i.castSucc) (hint j₀) fun ω => ?_).trans h1
  have hle : j₀ (L ω) ≤ jhat fun i => L ω i.castSucc := by
    rcases hj fun i => L ω i.castSucc with h | h
    · refine Finset.inf_le (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
      rw [Fin.sum_univ_castSucc]
      exact (add_le_add_right (hB ω _ _) _).trans h
    · rw [h]
      exact Fin.le_last _
  exact_mod_cast hanti ω (Fin.last n) hle

end Statistics

end Englib
