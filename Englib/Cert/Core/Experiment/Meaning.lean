/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.Experiment
public import Englib.Core.Experiment

/-!
# What a verified `design-of-experiments` certificate proves

The meaning of `Englib.Cert.Core.Experiment`, apart so that the checker runs without Mathlib. The
sizes of the effects and the measured values are real numbers.

## Main statements

* `Cert.VerifiedExperiment.estimate_truth`: **the estimate is the effect plus each neglected term
  times its alias entry, plus the weighted errors**.
* `Cert.VerifiedExperiment.integral_estimate`, `variance_estimate`: **its mean and its variance**,
  for errors with mean 0, one variance, and no correlation.
* `Cert.VerifiedExperiment.not_estimable`: **an effect said not to be estimable cannot be found**.
* `Cert.VerifiedExperiment.clear_sum`, `sum_mul_word`: **the claims on clear effects and on the
  resolution**.

## Tags

certificate, design of experiments, alias, variance, resolution
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory

namespace Englib.Cert

open Englib.Experiment

namespace VerifiedExperiment

variable (V : VerifiedExperiment)

/-- **The estimate of an effect is its size `β a`, plus each neglected term `γ k` times its alias
entry, plus the weighted errors of the tests.** -/
theorem estimate_truth {a : Fin V.P.model.size} {v : ℚ} {al : Array ℚ}
    (he : (V.P.effects.getD a default).Says v al) (β : Fin V.P.model.size → ℝ)
    (γ : Fin V.P.neglected.size → ℝ) (ε : Fin V.P.tests.size → ℝ) :
    V.P.estimate a (fun i => V.P.truth β γ i + ε i) =
      β a + ∑ k : Fin V.P.neglected.size, (al.getD k 0 : ℝ) * γ k +
        ∑ i : Fin V.P.tests.size, ((V.P.effects.getD a default).weight i : ℝ) * ε i :=
  Problem.estimate_truth V.ok he β γ ε

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ε : Fin V.P.tests.size → Ω → ℝ} {s : ℝ}

/-- **The mean of the estimate** is the size of the effect plus the neglected terms times their
alias entries. -/
theorem integral_estimate {a : Fin V.P.model.size} {v : ℚ} {al : Array ℚ}
    (he : (V.P.effects.getD a default).Says v al) (β : Fin V.P.model.size → ℝ)
    (γ : Fin V.P.neglected.size → ℝ) (hε : RandomErrors ε s μ) :
    ∫ ω, V.P.estimate a (fun i => V.P.truth β γ i + ε i ω) ∂μ =
      β a + ∑ k : Fin V.P.neglected.size, (al.getD k 0 : ℝ) * γ k :=
  Problem.integral_estimate V.ok he β γ hε

/-- **The variance of the estimate** is `v` times the variance `s` of one test. -/
theorem variance_estimate {a : Fin V.P.model.size} {v : ℚ} {al : Array ℚ}
    (he : (V.P.effects.getD a default).Says v al) (β : Fin V.P.model.size → ℝ)
    (γ : Fin V.P.neglected.size → ℝ) (hε : RandomErrors ε s μ) :
    Var[fun ω => V.P.estimate a (fun i => V.P.truth β γ i + ε i ω); μ] = v * s :=
  Problem.variance_estimate V.ok he β γ hε

/-- **No method can find an effect said not to be estimable**: another size of it gives the same
mean value in every test. -/
theorem not_estimable {a : Fin V.P.model.size} (he : (V.P.effects.getD a default).IsConfused)
    (β : Fin V.P.model.size → ℝ) (γ : Fin V.P.neglected.size → ℝ) :
    ∃ β' : Fin V.P.model.size → ℝ, β' a ≠ β a ∧ V.P.truth β' γ = V.P.truth β γ :=
  Problem.not_estimable V.ok he β γ

/-- **A claim `{"effects": m, "of": r}`**: every effect with `m` factors can be estimated, and each
product of `r` different factors (but the effect itself) adds nothing to its estimate. -/
theorem clear_sum {m r : ℕ} (hc : (m, r) ∈ V.P.clear) {a : Fin V.P.model.size}
    (ha : (V.P.model.getD a []).isWord m = true) {S : Finset ℕ} (hS : S ⊆ range V.P.k)
    (hr : #S = r) (hne : V.P.model.getD a [] ≠ wordTerm V.P.k (S.sort (· ≤ ·))) :
    (∃ v al, (V.P.effects.getD a default).Says v al) ∧
      ∑ i : Fin V.P.tests.size, (V.P.effects.getD a default).weight i * V.P.word S i = 0 :=
  Problem.clear_sum V.ok hc ha hS hr hne

/-- **A claim of resolution `R`**: two different products with together fewer than `R` factors are
orthogonal, so neither biases the other. -/
theorem sum_mul_word {R : ℕ} {W : List ℕ} (hR : V.P.resolution = some (R, W)) {S T : Finset ℕ}
    (hS : S ⊆ range V.P.k) (hT : T ⊆ range V.P.k) (hne : S ≠ T) (hlt : #S + #T < R) :
    ∑ i, V.P.word S i * V.P.word T i = 0 :=
  Problem.sum_mul_word V.ok hR hS hT hne hlt

end VerifiedExperiment

end Englib.Cert
