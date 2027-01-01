/-
Copyright (c) 2027 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.Probability.Sobol
public import Englib.Core.Probability.Sobol

/-!
# Sobol' indices: what a verified certificate means

The theorem about verified certificates that needs Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedSobol.sound`: the claimed bounds hold for the variances over the input
  distributions.
-/

@[expose] public section

open Englib.Cert Englib.Sobol MeasureTheory

namespace Englib.Cert

/-- The variance over the inputs of the mean of the model with the inputs of `S` known. -/
noncomputable def VerifiedSobol.explainedVariance (W : VerifiedSobol) (S : ℕ → Bool) : ℝ :=
  ∫ x, (known W.n W.u W.f S x - ∫ y, eval W.n W.f y ∂joint W.n W.u) ^ 2 ∂joint W.n W.u

lemma VerifiedSobol.explainedVariance_eq (W : VerifiedSobol) (S : ℕ → Bool) :
    W.explainedVariance S = (explained W.n W.u W.f S : ℝ) := by
  rw [explainedVariance, integral_model W.ranges, explained_eq_variance W.ranges]

/-- Each claimed share of the variance holds: alone, an input explains at least the first bound;
the others leave unexplained at most the second. -/
theorem VerifiedSobol.sound (W : VerifiedSobol) {c : SobolClaim} (hc : c ∈ W.claims) :
    let V := W.explainedVariance fun _ => true
    (∀ a, c.first = some a → (a : ℝ) * V ≤ W.explainedVariance fun j => j == c.input) ∧
    (∀ b, c.total = some b → V - W.explainedVariance (fun j => j != c.input) ≤ (b : ℝ) * V) := by
  have h := List.all_eq_true.1 W.valid c hc
  simp only [SobolClaim.ok, Bool.and_eq_true] at h
  have hv : (0 : ℝ) < variance W.n W.u W.f := by exact_mod_cast W.varies
  simp only [W.explainedVariance_eq]
  constructor
  · intro a ha
    have h1 := h.1.2
    rw [ha] at h1
    have h2 : a * variance W.n W.u W.f ≤ explained W.n W.u W.f fun j => j == c.input :=
      (le_div_iff₀ W.varies).1 (of_decide_eq_true h1)
    have h3 := (Rat.cast_le (K := ℝ)).2 h2
    rwa [Rat.cast_mul] at h3
  · intro b hb
    have h1 := h.2
    rw [hb] at h1
    have h2 : 1 - explained W.n W.u W.f (fun j => j != c.input) / variance W.n W.u W.f ≤ b :=
      of_decide_eq_true h1
    have h3 : variance W.n W.u W.f - explained W.n W.u W.f (fun j => j != c.input) ≤
        b * variance W.n W.u W.f := by
      rwa [one_sub_div W.varies.ne', div_le_iff₀ W.varies] at h2
    have h4 := (Rat.cast_le (K := ℝ)).2 h3
    rwa [Rat.cast_sub, Rat.cast_mul] at h4

end Englib.Cert
