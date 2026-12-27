/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Experiment.Defs
public import Englib.Core.MatQ
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Sort
public import Mathlib.Basic.Real.Basic
public import Mathlib.Probability.Moments.Variance

/-!
# Plans of tests: what can be estimated, what is confused with what, and how precisely

Several factors are changed over a few tests, and a linear model is fitted to the measured values:
a mean, an effect of each factor, perhaps some interactions. Before any test is made, the plan alone
decides three things: which effects can be found at all, which effects left out of the model would
pass for others (the *aliases*), and how much of the scatter of a test each estimate keeps.

The model: the value measured in test `i` is
`Σ_a β_a x_ia + Σ_k γ_k z_ik + ε_i`, where `x_ia` is the value of the term `a` of the model at the
levels of the test, `z_ik` that of a neglected term, and `ε_i` a random error. An estimate is a
weighted sum of the measured values.

## Main definitions

* `Experiment.Unbiased w X a`: the weights `w` give the size of the effect `a` exactly when the
  model is true and the tests have no error.
* `Experiment.RandomErrors ε s μ`: **the assumption on the errors**: each has mean 0 and variance
  `s`, and no two are correlated. They need not be normal or independent.
* `Experiment.Problem.truth`, `Experiment.Problem.estimate`: the mean values of the tests for given
  sizes of all the terms, and the estimate of an effect from measured values.

## Main statements

* `Experiment.Problem.estimate_truth`: **the estimate of an effect is its size plus each neglected
  term times its entry in the alias table**, plus the weighted errors.
* `Experiment.Problem.integral_estimate`, `Experiment.Problem.variance_estimate`: **the mean and the
  variance of the estimate**.
* `Experiment.Problem.variance_le`: **no other weights that give the effect exactly have a smaller
  variance** (Gauss–Markov).
* `Experiment.Problem.eq_estimate_of_normal`: the estimate is the least-squares one.
* `Experiment.Problem.not_estimable`: **an effect said not to be estimable cannot be found by any
  method**: another size of it gives the same mean value in every test.
* `Experiment.Problem.clear_sum`: the products of `r` factors that a claim calls clear of the
  effects with `m` factors add nothing to their estimates.
* `Experiment.Problem.sum_word`, `Experiment.Problem.sum_mul_word`: **with resolution `R`, every
  product of fewer than `R` factors sums to 0 over the tests, and two different products with
  together fewer than `R` factors are orthogonal**, so neither biases the other.

## Implementation notes

For levels coded `-1` and `1`, `β` is half of what many books call the effect (the mean at the high
level less the mean at the low level). The aliases are the same for both.

The *resolution* is defined here for any plan with two levels: the smallest number of factors whose
product does not sum to 0 over the tests. For a regular fractional plan this is the length of the
shortest word of its defining relation, the usual definition.

Nothing here is a test of significance: see the page of the certificate kind.

## References

* NIST/SEMATECH, *e-Handbook of Statistical Methods*, chapter 5 (Process Improvement), sections
  5.3.3.4 (fractional factorial designs), <https://doi.org/10.18434/M32189>.

## Tags

design of experiments, factorial, fractional, screening, alias, confounding, resolution, variance,
least squares, Gauss–Markov

## Summary

- Contents: a plan of tests with any levels and a linear model (mean, main effects, interactions,
  powers), the terms left out of it, and the least-squares estimates
- Results: **which effects can be estimated; how much each neglected term adds to each estimate; the
  variance of each estimate, the least possible; what the resolution of a two-level plan excludes**
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory
open scoped Matrix

namespace Englib

namespace Experiment

/-! ### Weights and estimates -/

section General

variable {N p q : Type} [Fintype N] [Fintype p] [Fintype q] [DecidableEq p]

/-- **The weights give the size of the effect `a`** when the model is true and the tests have no
error: `Σ_i w_i x_ib` is 1 for `b = a` and 0 for the other effects. -/
def Unbiased (w : N → ℝ) (X : Matrix N p ℝ) (a : p) : Prop :=
  ∀ b, ∑ i, w i * X i b = if a = b then 1 else 0

/-- **The estimate is the effect, plus the neglected terms, plus the errors**: with `y = X β + Z γ +
ε`, `Σ_i w_i y_i = β_a + Σ_k (Σ_i w_i z_ik) γ_k + Σ_i w_i ε_i`. -/
theorem Unbiased.sum_eq {w : N → ℝ} {X : Matrix N p ℝ} {a : p} (h : Unbiased w X a)
    (Z : Matrix N q ℝ) (β : p → ℝ) (γ : q → ℝ) (ε : N → ℝ) :
    ∑ i, w i * (∑ b, X i b * β b + ∑ k, Z i k * γ k + ε i) =
      β a + ∑ k, (∑ i, w i * Z i k) * γ k + ∑ i, w i * ε i := by
  have h1 : ∑ i, w i * ∑ b, X i b * β b = β a := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    have : ∀ b, ∑ i, w i * (X i b * β b) = (if a = b then 1 else 0) * β b := fun b => by
      rw [← h b, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp [this]
  have h2 : ∑ i, w i * ∑ k, Z i k * γ k = ∑ k, (∑ i, w i * Z i k) * γ k := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
  simp only [mul_add, Finset.sum_add_distrib, h1, h2]

/-- **Of all the weights that give the effect exactly, those that are combinations of the columns of
the model have the smallest sum of squares** (Gauss–Markov). -/
theorem Unbiased.sum_sq_le {w u : N → ℝ} {X : Matrix N p ℝ} {a : p} (h : Unbiased w X a)
    {c : p → ℝ} (hc : ∀ i, w i = ∑ b, X i b * c b) (hu : Unbiased u X a) :
    ∑ i, w i ^ 2 ≤ ∑ i, u i ^ 2 := by
  have h0 : ∑ i, w i * (u i - w i) = 0 := by
    have : ∀ i, w i * (u i - w i) = ∑ b, c b * (u i * X i b - w i * X i b) := fun i => by
      rw [hc i, Finset.sum_mul]
      exact Finset.sum_congr rfl fun b _ => by ring
    simp only [this]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, h b, hu b, sub_self, mul_zero]
  have h1 : ∀ i, u i ^ 2 = w i ^ 2 + 2 * (w i * (u i - w i)) + (u i - w i) ^ 2 :=
    fun i => by ring
  simp only [h1, Finset.sum_add_distrib, ← Finset.mul_sum, h0]
  have : 0 ≤ ∑ i, (u i - w i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  linarith

/-- **The estimate is the least-squares one**: any solution `b` of the normal equations
`Xᵀ X b = Xᵀ y` has it as its entry `a`. -/
theorem Unbiased.eq_of_normal {w : N → ℝ} {X : Matrix N p ℝ} {a : p} (h : Unbiased w X a)
    {c : p → ℝ} (hc : ∀ i, w i = ∑ b, X i b * c b) {y : N → ℝ} {b : p → ℝ}
    (hb : ∀ e, ∑ i, X i e * ∑ d, X i d * b d = ∑ i, X i e * y i) :
    ∑ i, w i * y i = b a := by
  have h1 := h.sum_eq (q := Empty) (fun _ k => k.elim) b (fun k => k.elim) 0
  simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, Pi.zero_apply, mul_zero,
    Finset.sum_const_zero] at h1
  rw [← h1]
  have : ∀ z : N → ℝ, ∑ i, w i * z i = ∑ e, c e * ∑ i, X i e * z i := fun z => by
    simp only [hc, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun i _ => by ring
  rw [this, this]
  exact Finset.sum_congr rfl fun e _ => by rw [hb e]

/-! ### Random errors -/

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **The assumption on the errors of the tests**: each has mean 0 and the same variance `s`, and
the errors of two different tests are not correlated. A drift during the tests, or a scatter that
grows with the value, breaks it. -/
structure RandomErrors (ε : N → Ω → ℝ) (s : ℝ) (μ : Measure Ω) : Prop where
  /-- Each error has a finite variance. -/
  memLp : ∀ i, MemLp (ε i) 2 μ
  /-- Each error has mean 0. -/
  mean : ∀ i, μ[ε i] = 0
  /-- Each error has the variance `s`. -/
  var : ∀ i, Var[ε i; μ] = s
  /-- The errors of two tests are not correlated. -/
  cov : ∀ i j, i ≠ j → cov[ε i, ε j; μ] = 0

/-- The mean of a constant plus weighted errors is the constant. -/
theorem RandomErrors.integral_sum {ε : N → Ω → ℝ} {s : ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (h : RandomErrors ε s μ) (w : N → ℝ) (m : ℝ) :
    ∫ ω, (m + ∑ i, w i * ε i ω) ∂μ = m := by
  have hi : ∀ i, Integrable (fun ω => w i * ε i ω) μ := fun i =>
    ((h.memLp i).integrable (by norm_num)).const_mul _
  rw [integral_add (integrable_const _) (integrable_finsetSum _ fun i _ => hi i),
    integral_finsetSum _ fun i _ => hi i]
  simp [integral_const_mul, h.mean]

/-- The variance of a constant plus weighted errors is `s` times the sum of the squares of the
weights. -/
theorem RandomErrors.variance_sum {ε : N → Ω → ℝ} {s : ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (h : RandomErrors ε s μ) (w : N → ℝ) (m : ℝ) :
    Var[fun ω => m + ∑ i, w i * ε i ω; μ] = (∑ i, w i ^ 2) * s := by
  classical
  have hm : ∀ i, MemLp (fun ω => w i * ε i ω) 2 μ := fun i => (h.memLp i).const_mul _
  have hs : AEStronglyMeasurable (fun ω => ∑ i, w i * ε i ω) μ :=
    (memLp_finsetSum _ fun i _ => hm i).aestronglyMeasurable
  rw [variance_const_add hs, variance_fun_sum hm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · rw [covariance_const_mul_left, covariance_const_mul_right,
      covariance_self (h.memLp i).aemeasurable, h.var]
    ring
  · intro j _ hj
    rw [covariance_const_mul_left, covariance_const_mul_right, h.cov i j hj.symm]
    ring
  · simp

end General

/-! ### The check is right -/

theorem entryQ_table (tests : Array (List ℚ)) (ts : Array Term) {i j : ℕ} (hi : i < tests.size)
    (hj : j < ts.size) :
    entryQ (table tests ts) i j = (ts.getD j []).val (tests.getD i []) := by
  simp [entryQ, table, Array.getD_eq_getD_getElem?, hi, hj]

namespace Problem

variable (P : Problem)

/-- The value of the term `a` of the model in the test `i`. -/
def x : Matrix (Fin P.tests.size) (Fin P.model.size) ℝ :=
  fun i a => (((P.model.getD a []).val (P.tests.getD i []) : ℚ) : ℝ)

/-- The value of the neglected term `k` in the test `i`. -/
def z : Matrix (Fin P.tests.size) (Fin P.neglected.size) ℝ :=
  fun i k => (((P.neglected.getD k []).val (P.tests.getD i []) : ℚ) : ℝ)

/-- **The mean value of each test**, when the terms of the model have the sizes `β` and the
neglected ones the sizes `γ`. -/
noncomputable def truth (β : Fin P.model.size → ℝ) (γ : Fin P.neglected.size → ℝ)
    (i : Fin P.tests.size) : ℝ :=
  ∑ b, P.x i b * β b + ∑ k, P.z i k * γ k

end Problem

/-- The weight of the test `i` in an estimate (0 for an effect that cannot be estimated). -/
def Effect.weight : Effect → ℕ → ℚ
  | .estimated _ w _ _, i => w.getD i 0
  | .confused _, _ => 0

/-- The effect is said to be estimable, with this variance and these aliases. -/
def Effect.Says (e : Effect) (v : ℚ) (al : Array ℚ) : Prop :=
  ∃ c w, e = .estimated c w v al

/-- The effect is said not to be estimable. -/
def Effect.IsConfused (e : Effect) : Prop := ∃ d, e = .confused d

namespace Problem

variable {P : Problem}

/-- **The estimate of the effect `a`** from the measured values `y`. -/
noncomputable def estimate (P : Problem) (a : Fin P.model.size) (y : Fin P.tests.size → ℝ) : ℝ :=
  ∑ i : Fin P.tests.size, ((P.effects.getD a default).weight i : ℝ) * y i

theorem check_effect (h : P.check = true) (a : Fin P.model.size) :
    (P.effects.getD a default).ok P.tests.size P.model.size P.neglected.size
      (table P.tests P.model) (table P.tests P.neglected) a = true := by
  simp only [check, effectsOk, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  exact h.1.1.2 a a.isLt

/-- What the check of an estimable effect gives, over the reals. -/
theorem says_facts (h : P.check = true) {a : Fin P.model.size} {v : ℚ} {al : Array ℚ}
    (he : (P.effects.getD a default).Says v al) :
    let w : Fin P.tests.size → ℝ := fun i => ((P.effects.getD a default).weight i : ℝ)
    Unbiased w P.x a ∧ (∃ c : Fin P.model.size → ℝ, ∀ i, w i = ∑ b, P.x i b * c b) ∧
      ∑ i, w i ^ 2 = v ∧ ∀ k : Fin P.neglected.size, ∑ i, w i * P.z i k = (al.getD k 0 : ℝ) := by
  have hk := check_effect h a
  obtain ⟨c, w, he⟩ := he
  rw [he] at hk ⊢
  simp only [Effect.ok, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    decide_eq_true_eq, MatQ.dot_eq, dotProduct] at hk
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hk
  simp only [Effect.weight]
  refine ⟨fun b => ?_, ⟨fun b => (c.getD b 0 : ℝ), fun i => ?_⟩, ?_, fun k => ?_⟩
  · have := h2 b
    simp only [entryQ_table _ _ (Fin.isLt _) b.isLt] at this
    have h := congrArg (Rat.cast (K := ℝ)) this
    simp only [Rat.cast_sum, Rat.cast_mul, apply_ite (Rat.cast (K := ℝ)), Rat.cast_one,
      Rat.cast_zero] at h
    simpa [x, Fin.ext_iff] using h
  · have := h1 i
    simp only [entryQ_table _ _ i.isLt (Fin.isLt _)] at this
    have h := congrArg (Rat.cast (K := ℝ)) this
    simpa only [Rat.cast_sum, Rat.cast_mul, x] using h
  · have h := congrArg (Rat.cast (K := ℝ)) h3
    simp only [Rat.cast_sum, Rat.cast_mul] at h
    rw [← h]
    exact Finset.sum_congr rfl fun i _ => by ring
  · have := h4 k
    simp only [entryQ_table _ _ (Fin.isLt _) k.isLt] at this
    have h := congrArg (Rat.cast (K := ℝ)) this
    simpa only [Rat.cast_sum, Rat.cast_mul, z] using h

/-- **The estimate is the size of the effect, plus each neglected term times its alias entry, plus
the weighted errors**: the values `y` are the true means plus the errors `ε`. -/
theorem estimate_truth (h : P.check = true) {a : Fin P.model.size} {v : ℚ} {al : Array ℚ}
    (he : (P.effects.getD a default).Says v al) (β : Fin P.model.size → ℝ)
    (γ : Fin P.neglected.size → ℝ) (ε : Fin P.tests.size → ℝ) :
    P.estimate a (fun i => P.truth β γ i + ε i) =
      β a + ∑ k : Fin P.neglected.size, (al.getD k 0 : ℝ) * γ k +
        ∑ i : Fin P.tests.size, ((P.effects.getD a default).weight i : ℝ) * ε i := by
  obtain ⟨h1, -, -, h4⟩ := says_facts h he
  rw [estimate]
  simp only [truth]
  rw [h1.sum_eq P.z β γ ε]
  simp only [h4]

/-- **If each neglected term is at most `g_k` in size, the neglected terms shift the estimate by at
most the sum of the alias entries (without sign) times `g_k`.** -/
theorem abs_bias_le {al : Array ℚ} {γ g : Fin P.neglected.size → ℝ} (hγ : ∀ k, |γ k| ≤ g k) :
    |∑ k : Fin P.neglected.size, (al.getD k 0 : ℝ) * γ k| ≤
      ∑ k : Fin P.neglected.size, |(al.getD k 0 : ℝ)| * g k :=
  (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun k _ => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hγ k) (abs_nonneg _)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ε : Fin P.tests.size → Ω → ℝ} {s : ℝ}

/-- **The mean of the estimate** over the random errors: the size of the effect plus the aliases. -/
theorem integral_estimate (h : P.check = true) {a : Fin P.model.size} {v : ℚ} {al : Array ℚ}
    (he : (P.effects.getD a default).Says v al) (β : Fin P.model.size → ℝ)
    (γ : Fin P.neglected.size → ℝ) (hε : RandomErrors ε s μ) :
    ∫ ω, P.estimate a (fun i => P.truth β γ i + ε i ω) ∂μ =
      β a + ∑ k : Fin P.neglected.size, (al.getD k 0 : ℝ) * γ k := by
  simp only [estimate_truth h he]
  exact hε.integral_sum _ _

/-- **The variance of the estimate** is `v` times that of one test. -/
theorem variance_estimate (h : P.check = true) {a : Fin P.model.size} {v : ℚ} {al : Array ℚ}
    (he : (P.effects.getD a default).Says v al) (β : Fin P.model.size → ℝ)
    (γ : Fin P.neglected.size → ℝ) (hε : RandomErrors ε s μ) :
    Var[fun ω => P.estimate a (fun i => P.truth β γ i + ε i ω); μ] = v * s := by
  simp only [estimate_truth h he]
  rw [hε.variance_sum, (says_facts h he).2.2.1]

/-- **No other weights do better**: a weighted sum of the measured values that gives the effect
exactly when the model is true has at least the variance `v` times that of one test. -/
theorem variance_le (h : P.check = true) {a : Fin P.model.size} {v : ℚ} {al : Array ℚ}
    (he : (P.effects.getD a default).Says v al) {u : Fin P.tests.size → ℝ}
    (hu : Unbiased u P.x a) (hε : RandomErrors ε s μ) (m : Fin P.tests.size → ℝ) :
    v * s ≤ Var[fun ω => ∑ i, u i * (m i + ε i ω); μ] := by
  obtain ⟨h1, ⟨c, hc⟩, h3, -⟩ := says_facts h he
  simp only [mul_add, Finset.sum_add_distrib]
  rw [hε.variance_sum, ← h3]
  have hs : ∀ _ : Fin P.tests.size, 0 ≤ s := fun i => hε.var i ▸ variance_nonneg _ _
  rcases isEmpty_or_nonempty (Fin P.tests.size) with he | ⟨⟨i⟩⟩
  · simp
  · exact mul_le_mul_of_nonneg_right (h1.sum_sq_le hc hu) (hs i)

/-- **The estimate is the least-squares one**: any `b` with `Xᵀ X b = Xᵀ y` has it as entry `a`. -/
theorem eq_estimate_of_normal (h : P.check = true) {a : Fin P.model.size} {v : ℚ} {al : Array ℚ}
    (he : (P.effects.getD a default).Says v al) {y : Fin P.tests.size → ℝ}
    {b : Fin P.model.size → ℝ}
    (hb : ∀ e, ∑ i, P.x i e * ∑ d, P.x i d * b d = ∑ i, P.x i e * y i) :
    P.estimate a y = b a := by
  obtain ⟨h1, ⟨c, hc⟩, -, -⟩ := says_facts h he
  exact h1.eq_of_normal hc hb

/-- **No method can find an effect said not to be estimable**: whatever the sizes of the effects,
others, with a different size of this one, give the same mean value in every test. -/
theorem not_estimable (h : P.check = true) {a : Fin P.model.size}
    (he : (P.effects.getD a default).IsConfused) (β : Fin P.model.size → ℝ)
    (γ : Fin P.neglected.size → ℝ) :
    ∃ β' : Fin P.model.size → ℝ, β' a ≠ β a ∧ P.truth β' γ = P.truth β γ := by
  have hk := check_effect h a
  obtain ⟨d, he⟩ := he
  rw [he] at hk
  simp only [Effect.ok, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    decide_eq_true_eq, MatQ.dot_eq, dotProduct] at hk
  obtain ⟨h1, h2⟩ := hk
  refine ⟨fun b => β b + (d.getD b 0 : ℝ), ?_, ?_⟩
  · simpa using h1
  · funext i
    have := h2 i
    simp only [entryQ_table _ _ i.isLt (Fin.isLt _)] at this
    have h := congrArg (Rat.cast (K := ℝ)) this
    simp only [Rat.cast_sum, Rat.cast_mul, Rat.cast_zero] at h
    simp only [truth, mul_add, Finset.sum_add_distrib]
    simp only [x]
    rw [h, add_zero]

end Problem

/-! ### Products of distinct factors -/

/-- `findWord` finds nothing: every choice of `r` columns passes the test. -/
theorem findWord_none {test : List ℕ → List ℚ → Bool} :
    ∀ (r : ℕ) (cs : List (ℕ × List ℚ)) (S : List ℕ) (col : List ℚ),
      findWord test r cs S col = none →
      ∀ T : List (ℕ × List ℚ), T.Sublist cs → T.length = r →
        test (S ++ T.map (·.1)) (T.foldl (fun c t => mulCol c t.2) col) = true
  | 0, cs, S, col, h, T, _, hT => by
    obtain rfl := List.length_eq_zero_iff.1 hT
    cases ht : test S col with
    | true => simpa using ht
    | false => simp [findWord, ht] at h
  | r + 1, [], S, col, _, T, hs, hT => by
    obtain rfl := List.sublist_nil.1 hs
    simp at hT
  | r + 1, (j, c) :: cs, S, col, h, T, hs, hT => by
    rw [findWord] at h
    split at h
    · simp at h
    · rename_i h1
      cases hs with
      | cons _ hs => exact findWord_none (r + 1) cs S col h T hs hT
      | cons_cons _ hs =>
        rename_i T
        have := findWord_none r cs (S ++ [j]) (mulCol col c) h1 T hs (by simpa using hT)
        simpa using this

/-- The column of a product of factors. -/
theorem foldl_mulCol (tests : List (List ℚ)) : ∀ (S : List ℕ) (g : List ℚ → ℚ),
    (S.map fun j => (j, tests.map fun x => x.getD j 0)).foldl (fun c t => mulCol c t.2)
      (tests.map g) = tests.map fun x => g x * (S.map fun j => x.getD j 0).prod
  | [], g => by simp
  | j :: S, g => by
    have h1 : mulCol (tests.map g) (tests.map fun x => x.getD j 0) =
        tests.map fun x => g x * x.getD j 0 := by
      simp [mulCol, List.zipWith_map, List.zipWith_self]
    simp only [List.map_cons, List.foldl_cons, h1]
    rw [foldl_mulCol tests S fun x => g x * x.getD j 0]
    simp only [List.prod_cons, mul_assoc]

/-- The weighted sum of a column. -/
theorem sum_mulCol {α : Type} (f : α → ℚ) : ∀ (w : List ℚ) (l : List α),
    (mulCol w (l.map f)).sum = ∑ i : Fin l.length, w.getD i 0 * f l[i]
  | [], l => by simp [mulCol]
  | v :: w, [] => by simp [mulCol]
  | v :: w, a :: l => by
    have := sum_mulCol f w l
    simp only [mulCol] at this
    simp only [mulCol, List.map_cons, List.zipWith_cons_cons, List.sum_cons, this]
    exact (Fin.sum_univ_succ (n := l.length) fun i => (v :: w).getD i 0 * f (a :: l)[i]).symm

namespace Problem

variable {P : Problem}

/-- What a search of `findWord` over the factors shows. -/
theorem findWord_columns {test : List ℕ → List ℚ → Bool} {r : ℕ}
    (h : findWord test r (columns P.k P.tests) [] (P.tests.toList.map fun _ => 1) = none)
    {S : List ℕ} (hS : S.Sublist (List.range P.k)) (hr : S.length = r) :
    test S (P.tests.toList.map fun x => (S.map fun j => x.getD j 0).prod) = true := by
  have := findWord_none r _ _ _ h (S.map fun j => (j, P.tests.toList.map fun x => x.getD j 0))
    (hS.map _) (by simpa using hr)
  rw [foldl_mulCol] at this
  simpa [Function.comp_def] using this

/-- The value of the product of the factors of `S` in the test `i`. -/
def word (P : Problem) (S : Finset ℕ) (i : Fin P.tests.size) : ℚ :=
  ∏ j ∈ S, (P.tests.getD i []).getD j 0

theorem sum_tests (f : List ℚ → ℚ) :
    (P.tests.toList.map f).sum = ∑ i : Fin P.tests.size, f (P.tests.getD i []) := by
  rw [← Fin.sum_univ_fun_getElem]
  simp only [Array.length_toList]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Array.getD_eq_getD_getElem?]

theorem sort_sublist {S : Finset ℕ} (hS : S ⊆ range P.k) :
    (S.sort (· ≤ ·)).Sublist (List.range P.k) := by
  refine List.sublist_of_subperm_of_pairwise (r := (· ≤ ·)) ?_ (S.pairwise_sort (· ≤ ·)) ?_
  · exact (S.sort_nodup (· ≤ ·)).subperm fun j hj => by
      simpa using hS ((S.mem_sort (· ≤ ·)).1 hj)
  · exact (List.pairwise_lt_range).imp fun h => h.le

theorem prod_sort (S : Finset ℕ) (f : ℕ → ℚ) :
    ((S.sort (· ≤ ·)).map f).prod = ∏ j ∈ S, f j := by
  rw [← List.prod_toFinset _ (S.sort_nodup (· ≤ ·)), Finset.sort_toFinset]

/-- **A product of `r` factors that is called clear of the effects with `m` factors adds nothing to
their estimates**: its alias entry, the weighted sum of its values, is 0. The product `S` itself, if
it is the effect `a`, is excepted. Every such effect of the model can be estimated. -/
theorem clear_sum (h : P.check = true) {m r : ℕ} (hc : (m, r) ∈ P.clear) {a : Fin P.model.size}
    (ha : (P.model.getD a []).isWord m = true) {S : Finset ℕ} (hS : S ⊆ range P.k)
    (hr : #S = r) (hne : P.model.getD a [] ≠ wordTerm P.k (S.sort (· ≤ ·))) :
    (∃ v al, (P.effects.getD a default).Says v al) ∧
      ∑ i : Fin P.tests.size, (P.effects.getD a default).weight i * P.word S i = 0 := by
  have hk := check_effect h a
  simp only [check, Bool.and_eq_true, List.all_eq_true] at h
  have h1 := h.1.2 _ hc
  simp only [notClear, Option.isNone_iff_eq_none] at h1
  have h2 := findWord_columns h1 (sort_sublist hS) (by simpa using hr)
  simp only [clearTest, List.all_eq_true, List.mem_range] at h2
  have h3 := h2 a a.isLt
  simp only [ha, Bool.not_true, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq, hne,
    false_or] at h3
  cases he : P.effects.getD a default with
  | confused d => simp [he] at h3
  | estimated c w v al =>
    refine ⟨⟨v, al, c, w, rfl⟩, ?_⟩
    rw [he] at h3
    simp only [decide_eq_true_eq, sum_mulCol] at h3
    rw [← h3]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Effect.weight, word, ← prod_sort]
    simp [Array.getD_eq_getD_getElem?]

/-- Every level of a plan with a resolution is `-1` or `1`. -/
theorem sq_level (h : P.twoLevel = true) (i : Fin P.tests.size) {j : ℕ} (hj : j < P.k) :
    (P.tests.getD i []).getD j 0 * (P.tests.getD i []).getD j 0 = 1 := by
  simp only [twoLevel, Array.all_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    decide_eq_true_eq] at h
  have := h i i.isLt j hj
  have he : P.tests.getD i [] = P.tests[i] := by simp [Array.getD_eq_getD_getElem?]
  rw [he]
  rcases this with h | h <;> · simp only [Fin.getElem_fin, h]; norm_num

theorem resolution_facts (h : P.check = true) {R : ℕ} {W : List ℕ}
    (hR : P.resolution = some (R, W)) : P.resolutionOk R W = true := by
  simp only [check, Bool.and_eq_true] at h
  simpa [hR] using h.2

/-- **With resolution `R`, every product of 1 to `R - 1` factors sums to 0 over the tests**: it is
as often `1` as `-1`. -/
theorem sum_word (h : P.check = true) {R : ℕ} {W : List ℕ} (hR : P.resolution = some (R, W))
    {S : Finset ℕ} (hS : S ⊆ range P.k) (h0 : S.Nonempty) (hlt : #S < R) :
    ∑ i, P.word S i = 0 := by
  have h1 := resolution_facts h hR
  simp only [resolutionOk, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h1
  have hp := h0.card_pos
  have h2 := h1.2 (#S - 1) (by omega)
  simp only [unbalanced, Option.isNone_iff_eq_none, Nat.sub_add_cancel hp] at h2
  have h3 := findWord_columns h2 (sort_sublist hS) (by simp)
  simp only [decide_eq_true_eq, sum_tests] at h3
  rw [← h3]
  exact Finset.sum_congr rfl fun i _ => (prod_sort S _).symm

/-- **With resolution `R`, two different products with together fewer than `R` factors are
orthogonal**: in a model that holds both, neither biases the other. So with resolution V two-factor
interactions are apart from the main effects and from each other; with IV, from the main effects
only; with III, not even from those. -/
theorem sum_mul_word (h : P.check = true) {R : ℕ} {W : List ℕ} (hR : P.resolution = some (R, W))
    {S T : Finset ℕ} (hS : S ⊆ range P.k) (hT : T ⊆ range P.k) (hne : S ≠ T)
    (hlt : #S + #T < R) : ∑ i, P.word S i * P.word T i = 0 := by
  classical
  have h1 := resolution_facts h hR
  simp only [resolutionOk, Bool.and_eq_true] at h1
  have h2 := h1.1.1.1.1.1
  have hU : symmDiff S T ⊆ range P.k := by
    intro j hj
    rcases Finset.mem_symmDiff.1 hj with h | h
    · exact hS h.1
    · exact hT h.1
  have hc : #(symmDiff S T) ≤ #S + #T := by
    refine (Finset.card_le_card fun j hj => ?_).trans (Finset.card_union_le S T)
    rcases Finset.mem_symmDiff.1 hj with h | h <;> simp [h.1]
  rw [← sum_word h hR hU (Finset.ne_empty_iff_nonempty.1 fun h0 => hne
    (symmDiff_eq_bot.1 h0)) (hc.trans_lt hlt)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e1 : P.word S i = P.word (S \ T) i * P.word (S ∩ T) i := by
    rw [mul_comm]; exact (Finset.prod_inter_mul_prod_sdiff S T _).symm
  have e2 : P.word T i = P.word (T \ S) i * P.word (S ∩ T) i := by
    rw [mul_comm, Finset.inter_comm]; exact (Finset.prod_inter_mul_prod_sdiff T S _).symm
  have e3 : P.word (S ∩ T) i * P.word (S ∩ T) i = 1 := by
    simp only [word, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun j hj =>
      sq_level h2 i (by simpa using hS (Finset.mem_inter.1 hj).1)
  have e4 : P.word (symmDiff S T) i = P.word (S \ T) i * P.word (T \ S) i := by
    rw [word, symmDiff_def, Finset.prod_union disjoint_sdiff_sdiff]
    rfl
  rw [e1, e2, e4]
  linear_combination (P.word (S \ T) i * P.word (T \ S) i) * e3

/-- **The resolution is not larger**: some product of `R` factors does not sum to 0. -/
theorem exists_word (h : P.check = true) {R : ℕ} {W : List ℕ} (hR : P.resolution = some (R, W)) :
    ∃ S ⊆ range P.k, #S = R ∧ ∑ i, P.word S i ≠ 0 := by
  have h1 := resolution_facts h hR
  simp only [resolutionOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h1
  obtain ⟨⟨⟨⟨⟨-, h2⟩, h3⟩, h4⟩, h5⟩, -⟩ := h1
  refine ⟨W.toFinset, fun j hj => by simpa using h4 j (by simpa using hj), ?_, ?_⟩
  · rw [List.toFinset_card_of_nodup h3, h2]
  · rw [wordSum, sum_tests] at h5
    convert h5 using 3 with i
    exact List.prod_toFinset _ h3

end Problem

end Experiment

end Englib
