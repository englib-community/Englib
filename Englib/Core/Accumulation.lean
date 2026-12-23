/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Accumulation.Defs
public import Englib.Core.Float.Error
public import Mathlib.Basic.Real.Basic

/-!
# Errors accumulated over the steps of a repeated computation

An iteration, a recursion, a time-stepping loop, a feedback loop: each step carries the errors of
the earlier ones and adds its own. If each step amplifies an earlier error by at most `L` (a
Lipschitz constant of the step, in the norm of the errors) and adds at most `δ` (its rounding,
truncation or model error), the error `e` satisfies `e_{t+1} ≤ L e_t + δ`, so that
`e_k ≤ Lᵏ e₀ + δ (1 − Lᵏ) / (1 − L)`; when `L < 1` it stays below `max e₀ (δ / (1 − L))` at
every step, for ever. When `L ≥ 1` the bound grows with the number of steps.

What it does not say: that a given step has these `L` and `δ`; they are the evidence to bring
(for rounding in linear loops, `float-error-bound` computes them itself).

## Main definitions

* `Accumulation.accumUp` (in `Defs`): the checker's bound.

## Main statements

* `Accumulation.horizon_le`, `Accumulation.forever_le`: the bound over a horizon and for ever.
* `Accumulation.accumUp_spec`: **every error sequence with these `L` and `δ` stays within the
  checker's bound.**

## Tags

error propagation, accumulation, recurrence, Lipschitz, loop, iteration, stability

## Summary

- Contents: errors accumulated by repeated computations (loops, recursions, time steps)
- Results: bound over a horizon and for ever, from the amplification and the error per step
-/

@[expose] public section

namespace Englib

namespace Accumulation

variable {L δ : ℚ} {e : ℕ → ℝ}

/-- **Over a horizon**: from a bound `B` on the error at step `t`, every error up to `k` more
steps is within `horizonUp`, and `m ≤ horizonUp`. -/
theorem horizon_le (hL : 0 ≤ L) (hstep : ∀ t, e (t + 1) ≤ L * e t + δ) :
    ∀ (k t : ℕ) (B m : ℚ), e t ≤ B → B ≤ m →
      m ≤ horizonUp L δ k B m ∧ ∀ s ≤ k, e (t + s) ≤ horizonUp L δ k B m
  | 0, t, B, m, hB, hBm => by
    refine ⟨le_rfl, fun s hs => ?_⟩
    obtain rfl : s = 0 := by omega
    simp only [horizonUp, add_zero]
    exact hB.trans (by exact_mod_cast hBm)
  | k + 1, t, B, m, hB, hBm => by
    simp only [horizonUp]
    set B' := Float.upQ (L * B + δ)
    have hB' : e (t + 1) ≤ B' := by
      have h1 := hstep t
      have h2 : (L : ℝ) * e t ≤ L * B := mul_le_mul_of_nonneg_left hB (by exact_mod_cast hL)
      have h3 : ((L * B + δ : ℚ) : ℝ) ≤ B' := by exact_mod_cast Float.le_upQ _
      push_cast at h3
      linarith
    obtain ⟨hm, hs⟩ := horizon_le hL hstep k (t + 1) B' (max m B') hB' (le_max_right _ _)
    refine ⟨(le_max_left _ _).trans hm, fun s hsk => ?_⟩
    rcases s with _ | s
    · simp only [add_zero]
      exact hB.trans (by exact_mod_cast hBm.trans ((le_max_left _ _).trans hm))
    · have := hs s (by omega)
      rwa [show t + 1 + s = t + (s + 1) by omega] at this

/-- **For ever**: if `L < 1`, every error is within `max e₀ (δ / (1 − L))`. -/
theorem forever_le {e0 : ℚ} (hL : 0 ≤ L) (hL1 : L < 1) (he0 : e 0 ≤ e0)
    (hstep : ∀ t, e (t + 1) ≤ L * e t + δ) : ∀ t, e t ≤ foreverBound L δ e0 := by
  have hpos : (0 : ℚ) < 1 - L := by linarith
  have keep : L * foreverBound L δ e0 + δ ≤ foreverBound L δ e0 := by
    unfold foreverBound
    have h1 : δ / (1 - L) ≤ max e0 (δ / (1 - L)) := le_max_right _ _
    have h2 : δ ≤ (1 - L) * max e0 (δ / (1 - L)) := by
      rw [div_le_iff₀ hpos] at h1; linarith
    linarith
  intro t
  induction t with
  | zero => exact he0.trans (by exact_mod_cast le_max_left _ _)
  | succ t ih =>
    have h1 := hstep t
    have h2 : (L : ℝ) * e t ≤ L * foreverBound L δ e0 :=
      mul_le_mul_of_nonneg_left ih (by exact_mod_cast hL)
    have h3 : ((L * foreverBound L δ e0 + δ : ℚ) : ℝ) ≤ foreverBound L δ e0 := by
      exact_mod_cast keep
    push_cast at h3
    linarith

/-- **The checker's bound**: if `accumUp L δ e₀ steps = some r`, every error sequence with
`e₀` at the start and `e_{t+1} ≤ L e_t + δ` stays within `r`: at every step up to `steps`, or at
every step if `steps` is not given. -/
theorem accumUp_spec {e0 r : ℚ} {steps : Option ℕ} (h : accumUp L δ e0 steps = some r)
    (he0 : e 0 ≤ e0) (hstep : ∀ t, e (t + 1) ≤ L * e t + δ) (t : ℕ)
    (ht : ∀ k, steps = some k → t ≤ k) : e t ≤ r := by
  unfold accumUp at h
  split at h
  case isFalse => cases h
  rename_i hc
  cases steps with
  | some k =>
    simp only [Option.some.injEq] at h
    subst h
    have := (horizon_le hc.1 hstep k 0 e0 e0 he0 le_rfl).2 t (ht k rfl)
    simpa using this
  | none =>
    simp only at h
    split at h
    case isFalse => cases h
    rename_i hL1
    simp only [Option.some.injEq] at h
    subst h
    exact forever_le hc.1 hL1 he0 hstep t

end Accumulation

end Englib
